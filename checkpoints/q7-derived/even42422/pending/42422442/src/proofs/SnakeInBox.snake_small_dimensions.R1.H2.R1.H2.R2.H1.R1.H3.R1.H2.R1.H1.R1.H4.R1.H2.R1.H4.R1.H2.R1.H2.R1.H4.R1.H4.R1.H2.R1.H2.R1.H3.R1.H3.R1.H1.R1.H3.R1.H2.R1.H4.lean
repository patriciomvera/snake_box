import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s24523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 98967723868206) (lf 1433647) (lf 1433647)) (node (lf 61028331806791) (lf 936838887815544859) (lf 61028331806791) (lf 61028331806791)) (node (lf 68726792478797) (lf 8560181053094384680996) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3020136461) (lf 12214362166) (lf 3020136461) (lf 3020136461)) (node (lf 134702859460773) (lf 123159664394326) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426780905495) (lf 9076428662987640897544) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367919587536) (lf 8560226100085774745656) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10256777044238822162438) (lf 107213927071788) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094074909) (lf 7379481350381815316524) (lf 4094074909) (lf 4094074909)) (node (lf 8389369933) (lf 666609715228344332) (lf 8389369933) (lf 8389369933)) (lf 136905775456441)) (node (node (lf 8412526040113556504708) (lf 131948912164931) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486466154191170060422) (lf 8855446073854818779212) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 936830091722784788) (lf 7047258181) (lf 7047258181)) (lf 3440927))) (node (node (node (lf 1597587) (lf 3375457) (lf 1597587) (lf 1597587)) (node (lf 1071961176731410602) (lf 117659824472116) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 62127843418185) (lf 96767425675312) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823917) (lf 7305703377987562766374) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 647179) (lf 16107044931) (lf 647179) (lf 647179)) (node (lf 101717107859607) (lf 7896017197248293535772) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116066455) (lf 7969732104954111623176) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724936101522781798484) (lf 1062968266563715140) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1302683) (lf 1135002771931029550) (lf 1302683) (lf 1302683)) (node (lf 4362592311) (lf 954857684640317484) (lf 4362592311) (lf 4362592311)) (node (lf 6376054863) (lf 8707601870102859120652) (lf 6376054863) (lf 6376054863)) (lf 139104597410012)) (node (node (lf 12416508041) (lf 136355549306992) (lf 12416508041) (lf 12416508041)) (node (lf 57730333745221) (lf 747682759421771784) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 747680006079299606) (lf 7986815079) (lf 7986815079)) (lf 3391789))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 1080987069898653896) (lf 114359611818052) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503521126143666995246) (lf 8707755006783841157158) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1225023082331209736) (lf 1008892084880957468) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 171528109367350) (lf 7379472335485979164702) (lf 171528109367350) (lf 171528109367350)) (node (lf 1549291054346960968) (lf 8781442887394336833544) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 139104664461525) (lf 9076861042636729712710) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12819095703) (lf 1135007169977540662) (lf 12819095703) (lf 12819095703)) (node (lf 4362575921) (lf 1117009267498057774) (lf 4362575921) (lf 4362575921)) (node (lf 123709890961617) (lf 9002803818478277361676) (lf 123709890961617) (lf 123709890961617)) (lf 3187075)) (node (node (lf 1044936279761125512) (lf 116558702215196) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107668906121) (lf 738675560435449868) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 6494001601647080685604) (lf 16577781959) (lf 16577781959)) (lf 3408193))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 116561923440716) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 1062977065811017832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129722695729) (lf 8560181059691454447664) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10182981046450943836164) (lf 963857187447791646) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564861) (lf 7896071241543333707806) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 8560226073697495678984) (lf 1810635) (lf 1810635)) (lf 16712130803)) (node (node (lf 1351843) (lf 918844288233209928) (lf 1351843) (lf 1351843)) (node (lf 97926681115943860034904130) (lf 900825483825446976) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1892581) (lf 8781713105571002810380) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 90671650296583557193433100) (lf 131951999451166) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59929625468997) (lf 792718756500865044) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175145189) (lf 8781442902787499622436) (lf 16175145189) (lf 16175145189)) (lf 3391821)))) (node (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 112161863598126) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 1044925283906158628) (lf 6375989319) (lf 6375989319)) (node (lf 68726792233005) (lf 8560226089090658467876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95118293049483) (lf 13422362691) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 131956428636256) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511405016791359471638) (lf 666607516205088776) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085497268139327664) (lf 972886377069330500) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 118208171532423) (lf 136350985904172) (lf 118208171532423) (lf 118208171532423)) (node (lf 8389107741) (lf 7822230229749414133804) (lf 8389107741) (lf 8389107741)) (node (lf 15101305037) (lf 8707529812508821061644) (lf 15101305037) (lf 15101305037)) (lf 136905641107641)) (node (node (lf 10847144907794593103878) (lf 963886874261880899) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933166964805) (lf 1080987063388209230) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 7969885233938512265236) (lf 7852564549) (lf 7852564549)) (lf 3195173))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 35737416622125) (lf 138550545711156) (lf 35737416622125) (lf 35737416622125)) (node (lf 7583965261) (lf 1044931880975925296) (lf 7583965261) (lf 7583965261)) (node (lf 139104127590605) (lf 7305739406784581795878) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 647215) (lf 16912769148) (lf 647215) (lf 647215)) (node (lf 135802505322647) (lf 7896071240443822080028) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076770979996205891734) (lf 6789149491433807593480) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104933028083) (lf 7969930297422576746566) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478020865789331144716) (lf 918833285130903604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4228309023) (lf 8264952088618760306734) (lf 4228309023) (lf 4228309023)) (node (lf 1843423) (lf 747674508521160716) (lf 1843423) (lf 1843423)) (lf 1139544861982818492)) (node (node (lf 11879620745) (lf 1135039055815114819) (lf 11879620745) (lf 11879620745)) (node (lf 48933703852041) (lf 828747552714588168) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927751) (lf 7674638250666331865110) (lf 7449927751) (lf 7449927751)) (lf 3244337))) (node (node (node (lf 1543577607) (lf 3195253) (lf 1543577607) (lf 1543577607)) (node (lf 12953460909) (lf 123158187999296) (lf 12953460909) (lf 12953460909)) (node (lf 16309199059) (lf 130852286480452) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 9076770953051996094502) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570207763) (lf 774708756708950046) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 7895990176750040891422) (lf 12953526455) (lf 12953526455)) (node (lf 136904298930391) (lf 891787497708224520) (lf 136904298930391) (lf 136904298930391)) (node (lf 9298276040563618513108) (lf 8707908156658962727000) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 15100797085) (lf 954868679756505152) (lf 15100797085) (lf 15100797085)) (node (lf 12953559225) (lf 7896071253637961613364) (lf 12953559225) (lf 12953559225)) (node (lf 1013431976714764496) (lf 891789696731480076) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3293443)) (node (node (lf 7181000715) (lf 16644276252) (lf 7181000715) (lf 7181000715)) (node (lf 1044953874296258696) (lf 891797947766325260) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 62129454243913) (lf 7674593222366639472676) (lf 62129454243913) (lf 62129454243913)) (lf 3178821))) (node (node (node (lf 4899020805) (lf 3244417) (lf 4899020805) (lf 4899020805)) (node (lf 64325255864357) (lf 16644669516) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510599237781) (lf 1108015261108060268) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 8560262124484747264048) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 136350381883422) (lf 117110136283269) (lf 117110136283269)) (node (lf 1564851) (lf 1117004868377739294) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 8560262102494514708488) (lf 1826971) (lf 1826971)) (lf 16712130743)) (node (node (lf 29140078338053) (lf 1080973869248479299) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943859833552900) (lf 136352327385152) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 6493992585651732906004) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 97318390292621) (lf 98967589650476) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947084) (lf 738675561106538518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 7305739405685070168100) (lf 16712081641) (lf 16712081641)) (lf 3539277)))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 1597573) (lf 1597573)) (node (lf 97318524510375) (lf 123156980039726) (lf 97318524510375) (lf 97318524510375)) (node (lf 53331750412365) (lf 828753601303609382) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 9076734923155465437220) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 774704907278172292) (lf 639043) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499191) (lf 138554572243056) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 8781316786604770230280) (lf 135804250415315) (lf 135804250415315)) (node (lf 16443662547) (lf 1107994367903711300) (lf 16443662547) (lf 16443662547))) (node (node (lf 963870385950048390) (lf 900815593925050414) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980123837) (lf 8855301941074556616748) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 8559964867118130970636) (lf 16980353237) (lf 16980353237)) (lf 1121531562716496056)) (node (node (lf 8486322024707295297670) (lf 1135023662652096579) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 1117024664016519264) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443580645) (lf 6125057705276382412822) (lf 16443580645) (lf 16443580645)) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 62126769446959) (lf 12214452278) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085556937) (lf 1107982275759226928) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298240007368016167116) (lf 972868784883269670) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 401421) (lf 878296495806578716) (lf 401421) (lf 401421)) (node (lf 9076653869361651925142) (lf 7896125283639350624284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 8707610875103090622472) (lf 53332287348821) (lf 53332287348821)) (node (lf 139104664576181) (lf 9002947965552190685254) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312397) (lf 1080962874132160564) (lf 10537312397) (lf 10537312397)) (node (lf 1581247) (lf 900815588220796974) (lf 1581247) (lf 1581247)) (node (lf 1826975) (lf 8707610877302113878028) (lf 1826975) (lf 1826975)) (lf 15973728446)) (node (node (lf 15637717129) (lf 94568469331996) (lf 15637717129) (lf 15637717129)) (node (lf 128107132035271) (lf 972862740790706184) (lf 128107132035271) (lf 128107132035271)) (node (lf 6912794663) (lf 936831191234412566) (lf 6912794663) (lf 6912794663)) (lf 3178809))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 1080969475564880044) (lf 112163608428616) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1744981) (lf 1044943973456347206) (lf 1744981) (lf 1744981)) (node (lf 7584211053) (lf 972874282441408560) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161191059) (lf 810734798842003486) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184565) (lf 7084360459103108497438) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930377) (lf 1062924286098440200) (lf 136904298930377) (lf 136904298930377)) (node (lf 9298276040562678857908) (lf 9076870070726705397868) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 15033680028) (lf 1080969474624847936) (lf 15033680028) (lf 15033680028)) (node (lf 565315) (lf 963869282075787316) (lf 565315) (lf 565315)) (node (lf 827459) (lf 7969885229540465754124) (lf 827459) (lf 827459)) (lf 3178761)) (node (node (lf 11745452171) (lf 98966650126366) (lf 11745452171) (lf 11745452171)) (node (lf 99740291179273090748661770) (lf 1044920335097200652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621353597059760200) (lf 8781397866791225835556) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3342661))) (node (node (node (lf 109960357789828) (lf 10603749406) (lf 109960357789828) (lf 109960357789828)) (node (lf 93091568025198314593337364) (lf 15033172046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070630109332) (lf 6124949611188743929864) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507192107217) (lf 9076861030542101807152) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 954862087049461892) (lf 783720904101576748) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466523) (lf 136350045683742) (lf 1466523) (lf 1466523)) (node (lf 999920077649821850) (lf 8781695088973470040072) (lf 999920077649821850) (lf 999920077649821850)) (lf 16577781975)) (node (node (lf 10773348923200854310916) (lf 963882476215304259) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655336967) (lf 1117015865775882304) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990891) (lf 7674584206371291693076) (lf 1990891) (lf 1990891)) (lf 3375389)) (node (node (lf 103915460010125) (lf 112161729380396) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 891797948437413910) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449976939) (lf 9076626836764408348708) (lf 7449976939) (lf 7449976939)) (lf 3457359)))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 1597575) (lf 1597575)) (node (lf 131404458762415) (lf 100067638165556) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436465225) (lf 1044926383417786406) (lf 5436465225) (lf 5436465225)) (node (lf 139104127639725) (lf 8781695104366632828964) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980775231620) (lf 14228676692) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804250415255) (lf 6125057697579801018376) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 1071971067906097220) (lf 16309182643) (lf 16309182643))) (node (node (lf 237595) (lf 954858784151855150) (lf 237595) (lf 237595)) (node (lf 12684992669) (lf 7822320301741961707564) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 7305649320498383061004) (lf 1826911) (lf 1826911)) (lf 1007723)) (node (node (lf 15637733541) (lf 1135024762163740739) (lf 15637733541) (lf 15637733541)) (node (lf 57729259986953) (lf 698134917183275016) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 7305649325995941199894) (lf 16443547813) (lf 16443547813)) (lf 3260711))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 7583703085) (lf 131953610063926) (lf 7583703085) (lf 7583703085)) (node (lf 123159329734856) (lf 1062950677531951160) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007367613317292) (lf 1107976775717650470) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 663601) (lf 900827138327379996) (lf 663601) (lf 663601)) (node (lf 1515577) (lf 1008892084881047580) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438565960) (lf 7674638242969750470664) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 139104933028021) (lf 8707908146763358076998) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 121506572181645) (lf 100060793167926) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819226783) (lf 963865983540903982) (lf 12819226783) (lf 12819226783)) (node (lf 6510288977) (lf 7674638245168773726220) (lf 6510288977) (lf 6510288977)) (lf 8389402689)) (node (node (lf 15637880969) (lf 105563585773596) (lf 15637880969) (lf 15637880969)) (node (lf 128106595147913) (lf 1098963530357309448) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 8560181045397803286550) (lf 15638257831) (lf 15638257831)) (lf 3359035))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 131954818023496) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1062963871671484496) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584211025) (lf 1098975073886830640) (lf 7584211025) (lf 7584211025))) (node (node (lf 1220629) (lf 900806791725080606) (lf 1220629) (lf 1220629)) (node (lf 499755) (lf 9297969747952281223198) (lf 499755) (lf 499755)) (node (lf 1007699) (lf 8560181037701221892104) (lf 1007699) (lf 1007699)) (lf 1684411689229664310)) (node (node (lf 15033958556) (lf 136352327295040) (lf 15033958556) (lf 15033958556)) (node (lf 1630403) (lf 8855446060660679245876) (lf 1630403) (lf 1630403)) (node (lf 843843) (lf 8560262104693537964044) (lf 843843) (lf 843843)) (lf 3326217)) (node (node (lf 26941055082509) (lf 10603839518) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1071941932861472780) (lf 1679437) (lf 1679437)) (node (lf 16712016103) (lf 7674638258362913259556) (lf 16712016103) (lf 16712016103)) (lf 3260743))) (node (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 134702322573461) (lf 123159530176596) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 7674476113383164837896) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507191877809) (lf 1044936275599589432) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836371475) (lf 900827139401121836) (lf 47830836371475) (lf 47830836371475)) (node (lf 4362575925) (lf 1117015863494180894) (lf 4362575925) (lf 4362575925)) (node (lf 8389402717) (lf 9003083039456151584776) (lf 8389402717) (lf 8389402717)) (lf 136905775554793)) (node (node (lf 11611185285) (lf 136353132675139) (lf 11611185285) (lf 11611185285)) (node (lf 127008023044231) (lf 963880277192065096) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 6789194534027151147028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490077)) (node (node (lf 8707655931444491223180) (lf 123156845821996) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027697804) (lf 1107970730551590934) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040943787) (lf 1044925280483311652) (lf 16040943787) (lf 16040943787)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3424599) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 100067235512366) (lf 3288719399) (lf 3288719399)) (node (lf 5436465223) (lf 936838892849070116) (lf 5436465223) (lf 5436465223)) (node (lf 68727060930637) (lf 9002902910864219226148) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5167620109) (lf 12886237248) (lf 5167620109) (lf 5167620109)) (node (lf 134702859460757) (lf 131955757547606) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215151174) (lf 6051198663690790535176) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1085498367919587504) (lf 8560262128882793775160) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10256777044239291965446) (lf 954857684640227372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8389107765) (lf 7527055302971760164908) (lf 8389107765) (lf 8389107765)) (node (lf 6241755165) (lf 7305577262904345001996) (lf 6241755165) (lf 6241755165)) (lf 136905775325369)) (node (node (lf 1368103) (lf 16643637315) (lf 1368103) (lf 1368103)) (node (lf 1035945575395639430) (lf 1117024662674341964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047258149) (lf 972858889278619668) (lf 7047258149) (lf 7047258149)) (lf 3473695))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1071961176731410598) (lf 123157382692916) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436448841) (lf 891809493645049904) (lf 5436448841) (lf 5436448841)) (node (lf 139104396091597) (lf 7969786164642314584102) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 385031) (lf 2031779) (lf 385031) (lf 385031)) (node (lf 135802102669479) (lf 8264952078723155656732) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571270) (lf 8781388844198808289288) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101522781667380) (lf 1098997064119550020) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269907) (lf 1135014320159031342) (lf 1269907) (lf 1269907)) (node (lf 4362592303) (lf 963864884029276204) (lf 4362592303) (lf 4362592303)) (node (lf 6376054815) (lf 9002749775282748817420) (lf 6376054815) (lf 6376054815)) (lf 139104597409980)) (node (node (lf 15637880999) (lf 136355548889155) (lf 15637880999) (lf 15637880999)) (node (lf 48933166948361) (lf 792708304429342728) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 7969741119849947774998) (lf 7047274567) (lf 7047274567)) (lf 3457325))) (node (node (node (lf 738671712145571973) (lf 3285391) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 12953460911) (lf 12885540928) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 118757658394692) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 9002902911963730853926) (lf 16175194347) (lf 16175194347))) (node (node (lf 1204243) (lf 1080949679992627228) (lf 1204243) (lf 1204243)) (node (lf 171528109367348) (lf 7895981169550786134046) (lf 171528109367348) (lf 171528109367348)) (node (lf 123709622509781) (lf 9002803816279254106120) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104664461493) (lf 8560262142076933308496) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14966579351) (lf 918839882200670272) (lf 14966579351) (lf 14966579351)) (node (lf 4362543153) (lf 1117015864567922734) (lf 4362543153) (lf 4362543153)) (node (lf 15101305049) (lf 9076590794773249785868) (lf 15101305049) (lf 15101305049)) (lf 3195139)) (node (node (lf 1044936280432230536) (lf 117658213859356) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1044953874766045382) (lf 747682759690207244) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16577781927) (lf 6789149506826970382372) (lf 16577781927) (lf 16577781927)) (lf 3440961))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 29140480991253) (lf 117661435084876) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632852) (lf 1071986464089030764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194609) (lf 9076689893756261417008) (lf 7584194609) (lf 7584194609))) (node (node (lf 10182981059645083369476) (lf 1008895937332641822) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548467) (lf 1116998271307874334) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 8707800026287440527368) (lf 1810587) (lf 1810587)) (lf 136905775538359)) (node (node (lf 1368227) (lf 109962102161480) (lf 1368227) (lf 1368227)) (node (lf 97926090784102505085681668) (lf 7896125303430559924288) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925349) (lf 9003074034455920082956) (lf 1925349) (lf 1925349)) (lf 3358995)) (node (node (lf 90673421184014633310388236) (lf 16644292638) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928551661581) (lf 828747553519894548) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712016101) (lf 9002803831672416895012) (lf 16712016101) (lf 16712016101)) (lf 3440973)))) (node (node (node (node (lf 1138821) (lf 3211609) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 11677581358) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 1044925281758674980) (lf 7449731143) (lf 7449731143)) (node (lf 110016382146554406048989228) (lf 8707800041680603316260) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 95118293049477) (lf 13691543628) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002839869819446395028) (lf 16644833376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215052822) (lf 7305577260705321746440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1990771) (lf 1044943972181000260) (lf 1990771) (lf 1990771))) (node (node (lf 819742003734659206) (lf 810743594935025710) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559221) (lf 7896026213243641315372) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 6051207673089068548108) (lf 16980386013) (lf 16980386013)) (lf 136904835801273)) (node (node (lf 10847144912192639614982) (lf 1008922871206674499) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729259987013) (lf 136354475016270) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564517) (lf 8560181044298291658772) (lf 7852564517) (lf 7852564517)) (lf 3227941))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 3288719405) (lf 105565330604086) (lf 3288719405) (lf 3288719405)) (node (lf 7583965257) (lf 1062946279485440048) (lf 7583965257) (lf 7583965257)) (node (lf 139104127590573) (lf 7969822193439333613606) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301985311) (lf 16912449603) (lf 5301985311) (lf 5301985311)) (node (lf 135801968320663) (lf 1116998271173656604) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 747672309497905160) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905641320661) (lf 8560226107782356140102) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10478164998020038606868) (lf 98961281540148) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575607) (lf 864786791201767470) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 7305658327697637818380) (lf 15101321375) (lf 15101321375)) (lf 16510730462)) (node (node (lf 15637815461) (lf 138555109433468) (lf 15637815461) (lf 15637815461)) (node (lf 57729796874249) (lf 85221278515208) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927719) (lf 7969786155846221561878) (lf 7449927719) (lf 7449927719)) (lf 3424565))) (node (node (node (lf 2617319431) (lf 3277173) (lf 2617319431) (lf 2617319431)) (node (lf 16174686381) (lf 131954281152576) (lf 16174686381) (lf 16174686381)) (node (lf 16309215443) (lf 936857584546742342) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 9076861025044543668262) (lf 16040911023) (lf 16040911023))) (node (node (lf 82814444134824463330082835) (lf 774706001822973982) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 136902151184567) (lf 8264925058224903012382) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622493385) (lf 936823494653018120) (lf 123709622493385) (lf 123709622493385)) (node (lf 9298276040563618513076) (lf 9076843038133824847960) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 15101075615) (lf 963875879145463872) (lf 15101075615) (lf 15101075615)) (node (lf 12953559217) (lf 8855301945472603127860) (lf 12953559217) (lf 12953559217)) (node (lf 843877) (lf 972854491232108556) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 11745468587) (lf 138548935098396) (lf 11745468587) (lf 11745468587)) (node (lf 1044953874766045320) (lf 936833944040112140) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 13282160193960349040712) (lf 7969741127546529169444) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3195205))) (node (node (node (lf 1188989884648439812) (lf 10940022812) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 64325255864341) (lf 138552156323916) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771093) (lf 1108015258960576620) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 8707836077074692112432) (lf 7583965233) (lf 7583965233))) (node (node (lf 810733704834072708) (lf 136350045593630) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564843) (lf 963857187447881758) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 8707836055084459556872) (lf 1728715) (lf 1728715)) (lf 136905775308983)) (node (node (lf 55528894341157) (lf 136352864206915) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630279) (lf 1117009268706017344) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 6789140490831622602772) (lf 1990887) (lf 1990887)) (lf 3162391)) (node (node (lf 97318390243469) (lf 100067101294636) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 747682760361295894) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 7674674287159932289060) (lf 16175145161) (lf 16175145161)) (lf 3359055)))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 1138823) (lf 1138823)) (node (lf 131403519221931) (lf 131953073193006) (lf 131403519221931) (lf 131403519221931)) (node (lf 62127843434573) (lf 91269867536422) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057873101) (lf 8560262117887677497380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095354028164) (lf 1597518) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508531) (lf 16913465468) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881991) (lf 6493929528659879837704) (lf 122610110881991) (lf 122610110881991)) (node (lf 16443662515) (lf 972891874627551300) (lf 16443662515) (lf 16443662515))) (node (node (lf 963870386419851398) (lf 900815587818102830) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12685058221) (lf 1116998272247398444) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 6125057699778824273932) (lf 14832803997) (lf 14832803997)) (lf 1121530463204868280)) (node (node (lf 11879637157) (lf 1008923970718318659) (lf 11879637157) (lf 11879637157)) (node (lf 44535120453641) (lf 1135043460572610656) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 6493992586751244533782) (lf 15638241445) (lf 15638241445)) (lf 3162407))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 7583703087) (lf 116560447045686) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579145) (lf 101165472186424) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368016167084) (lf 1044926379994939430) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 663565) (lf 783712101566103580) (lf 663565) (lf 663565)) (node (lf 9076626847213796245654) (lf 8265060165114212745244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106603593) (lf 9002758780282980319240) (lf 48934106603593) (lf 48934106603593)) (node (lf 134706483601589) (lf 8560262136579375169606) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12684861589) (lf 864791188510081078) (lf 12684861589) (lf 12684861589)) (node (lf 12819292335) (lf 7896107279136445759534) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 6789194529629104635916) (lf 1843297) (lf 1843297)) (lf 135255903944894)) (node (node (lf 12416589961) (lf 95667980976156) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614601) (lf 1044920334828765192) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040927463) (lf 972859988790247446) (lf 16040927463) (lf 16040927463)) (lf 3211577))) (node (node (node (lf 581639) (lf 3277175) (lf 581639) (lf 581639)) (node (lf 3691421747) (lf 13422411848) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1062958374113345606) (lf 46734814781461) (lf 46734814781461)) (node (lf 62129856946225) (lf 1044931877553078320) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 819741998096760862) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 810734799580200990) (lf 16711622837) (lf 16711622837)) (node (lf 1117012018962530504) (lf 1098953083654275080) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2023543) (lf 9076897092324469669996) (lf 2023543) (lf 2023543))) (node (node (lf 123158188507292) (lf 1080969471201927232) (lf 123158188507292) (lf 123158188507292)) (node (lf 581699) (lf 1008905279020580916) (lf 581699) (lf 581699)) (node (lf 827427) (lf 8560181039900245147660) (lf 827427) (lf 827427)) (lf 3211529)) (node (node (lf 15772016811) (lf 105563719991326) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 1044912087619141644) (lf 15772262603) (lf 15772262603)) (node (lf 1621357445551800392) (lf 6789194542823244169252) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3162439))) (node (node (node (lf 1138699) (lf 13087522846) (lf 1138699) (lf 1138699)) (node (lf 101716973740197) (lf 16107044942) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 6493884492663606050824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507192107185) (lf 891813885987291192) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7822230220957683957892) (lf 878297596391964716) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1400987) (lf 7896161313535881281566) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 8781713103371979554824) (lf 1810525) (lf 1810525)) (lf 16577781943)) (node (node (lf 10773348927598900822020) (lf 1008918473160097859) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821735768226848834) (lf 1117024661869035584) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925315) (lf 7969732111551181389844) (lf 1925315) (lf 1925315)) (lf 3391773)) (node (node (lf 130303739076749) (lf 11543363628) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 972862741730230294) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 891802890871013412) (lf 16040960235) (lf 16040960235)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 855780697969082534) (lf 112162266251316) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 62128917192783) (lf 1062940781927301158) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307900154029) (lf 9003056033251550101540) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 918828892453707908) (lf 14362001475) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508503) (lf 7527046286976412385308) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116164807) (lf 6493992579054663139336) (lf 135804116164807) (lf 135804116164807)) (node (lf 1108019665060905138) (lf 1098992666072973380) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 253979) (lf 963865983540813870) (lf 253979) (lf 253979)) (node (lf 16980091053) (lf 7822338316140471222316) (lf 16980091053) (lf 16980091053)) (node (lf 6510338135) (lf 7674584201973245181964) (lf 6510338135) (lf 6510338135)) (lf 2072701)) (node (node (lf 12416589991) (lf 136354475565152) (lf 12416589991) (lf 12416589991)) (node (lf 48933703852101) (lf 698139315229851656) (lf 48933703852101) (lf 48933703852101)) (node (lf 1099008067021611172) (lf 7674584207470803320854) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 7583834161) (lf 16644489270) (lf 7583834161) (lf 7583834161)) (node (lf 131955422757064) (lf 1098979474550980664) (lf 131955422757064) (lf 131955422757064)) (node (lf 1957999) (lf 7674737338654227218470) (lf 1957999) (lf 1957999))) (node (node (lf 3288440841) (lf 918841536836894748) (lf 3288440841) (lf 3288440841)) (node (lf 35737953558581) (lf 9298113862040845713436) (lf 35737953558581) (lf 35737953558581)) (node (lf 1549291054346977364) (lf 7969786148149640167432) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641205973) (lf 8781695123058330501190) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 8117414155484147122316) (lf 954863182198366262) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564847) (lf 1008901980485697582) (lf 1564847) (lf 1564847)) (node (lf 12986944728738600517712) (lf 7969786150348663422988) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 7584096321)) (node (node (lf 828759099600830600) (lf 109961632350236) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 128107668971721) (lf 1107970729612066824) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577847527) (lf 8560262110191096102934) (lf 16577847527) (lf 16577847527)) (lf 3506491))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 12282388627) (lf 16644636744) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1071971070926241872) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584210993) (lf 1107982273275789360) (lf 7584210993) (lf 7584210993))) (node (node (lf 29139004465171) (lf 918821190502998046) (lf 29139004465171) (lf 29139004465171)) (node (lf 516147) (lf 7896026205547059920926) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 8707754990291166740488) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 1684411689229533238)) (node (node (lf 303139) (lf 136352529645632) (lf 303139) (lf 303139)) (node (lf 1663171) (lf 1117024661063729204) (lf 1663171) (lf 1663171)) (node (lf 876611) (lf 8707836057283482812428) (lf 876611) (lf 876611)) (lf 3211535)) (node (node (lf 59926672416805) (lf 116558836432926) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 1098963530625744908) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 7969786163542802956324) (lf 15638257865) (lf 15638257865)) (lf 3293511))) (node (node (node (lf 13624254603) (lf 11677491246) (lf 13624254603) (lf 13624254603)) (node (lf 103916265447573) (lf 131955623329876) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 7969624018563054534664) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 7674737348549831868472) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 47832447049751) (lf 918828892922937388) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362575917) (lf 1117024659587334174) (lf 4362575917) (lf 4362575917)) (node (lf 6510321693) (lf 6051198665889813790732) (lf 6510321693) (lf 6510321693)) (lf 136905775554777)) (node (node (lf 15369347237) (lf 116553870327875) (lf 15369347237) (lf 15369347237)) (node (lf 1035945575462789314) (lf 8855392028460266979400) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 792714902841458708) (lf 1876069) (lf 1876069)) (lf 3522845)) (node (node (lf 8707709976289488486540) (lf 131952938975276) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132620) (lf 747687708499165220) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15772246187) (lf 1107975676206022692) (lf 15772246187) (lf 15772246187)) (lf 3473749))))) (node (node (node (node (node (lf 548871) (lf 3473751) (lf 548871) (lf 548871)) (node (lf 61026184060967) (lf 105564793733166) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449747535) (lf 936838890701586468) (lf 7449747535) (lf 7449747535)) (node (lf 68727060930605) (lf 9076689887159191650340) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5167751181) (lf 12885450816) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 16644751446) (lf 134702322458773) (lf 134702322458773)) (node (lf 103366625961301253300994070) (lf 6124985639985762959368) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1085498367919390896) (lf 9076861034940148318264) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 100615985488019) (lf 1080958476085649452) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094009373) (lf 8855220876281263800364) (lf 4094009373) (lf 4094009373)) (node (lf 8389369885) (lf 7969660049559096819724) (lf 8389369885) (lf 8389369885)) (lf 136905641238745)) (node (node (lf 56628540203047) (lf 138549404860494) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 963886874261880910) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1044916484390289428) (lf 7315693637) (lf 7315693637)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3440993) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 131953475846196) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192781) (lf 936845489918836784) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091565) (lf 8707655927592038826022) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 385055) (lf 2031683) (lf 385055) (lf 385055)) (node (lf 135802102669463) (lf 7896026204447548293148) (lf 135802102669463) (lf 135802102669463)) (node (lf 8191327264458147414166) (lf 9002749773083725561864) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13724904574675183108148) (lf 1062977062656868420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 819754099167117364) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 1117009267363840044) (lf 4362592287) (lf 4362592287)) (node (lf 6375989279) (lf 9076536751577721241612) (lf 6375989279) (lf 6375989279)) (lf 139104597278908)) (node (node (lf 15637733513) (lf 136355549569136) (lf 15637733513) (lf 15637733513)) (node (lf 57729259970569) (lf 792718755695558664) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 792716002353086486) (lf 7047274535) (lf 7047274535)) (lf 3506477))) (node (node (node (lf 1105927) (lf 3457393) (lf 1105927) (lf 1105927)) (node (lf 16174686383) (lf 116561118134336) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 127553751547972) (lf 5839167571) (lf 5839167571)) (node (lf 16175194343) (lf 8560262118987189125158) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 136350381867036) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 1116987276191432734) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762043093) (lf 9076590792574226530312) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664330421) (lf 9002983999846767853648) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 999903581552459926) (lf 105564055650368) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806208975238779568176) (lf 1117024660661076014) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305041) (lf 7305739392490930634764) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 1044936280432214152) (lf 123155772080156) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 972891882211819656) (lf 792718755963994124) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15503777959) (lf 747687702660694052) (lf 15503777959) (lf 15503777959)) (lf 3473729))) (node (node (node (lf 13356032135) (lf 3383707) (lf 13356032135) (lf 13356032135)) (node (lf 33538930286613) (lf 123158993305676) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974726246480931749908) (lf 1099008061853302892) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7584161873) (lf 7969930285327948841008) (lf 7584161873) (lf 7584161873))) (node (node (lf 117110136283283) (lf 1008893184392585246) (lf 117110136283283) (lf 117110136283283)) (node (lf 1548459) (lf 900806792127774750) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8781587002582412951560) (lf 1827027) (lf 1827027)) (lf 16712130791)) (node (node (lf 1400995) (lf 109956397858883) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 1117004870659440704) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 9076861010750892507148) (lf 1990885) (lf 1990885)) (lf 3178773)) (node (node (lf 90673421238059478307651596) (lf 138549069316126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939109294114947140) (lf 1044920335634071572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638241481) (lf 9076590807967389319204) (lf 15638241481) (lf 15638241481)) (lf 3457357)))) (node (node (node (node (lf 1204357) (lf 3277145) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 116559910174766) (lf 7449468967) (lf 7449468967)) (node (lf 100949364644900102929465414) (lf 1062939682415673380) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630434348) (lf 8781587017975575740452) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112711552835717) (lf 13690830915) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857884217955877012) (lf 138553498501216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038389123694614) (lf 7674512142180183867400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913395) (lf 1062958370958917700) (lf 7986913395) (lf 7986913395))) (node (node (lf 963857191810515078) (lf 819750800632234030) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12953559213) (lf 7379562415175108132908) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 6124994649384040972300) (lf 15101304989) (lf 15101304989)) (lf 1121531563521933528)) (node (node (lf 88859811120685952352403462) (lf 1080980466318344259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 136355548889166) (lf 40136939708425) (lf 40136939708425)) (node (lf 6778560549) (lf 8560262109091584475156) (lf 6778560549) (lf 6778560549)) (lf 3260709))) (node (node (node (lf 2483134469) (lf 3195235) (lf 2483134469) (lf 2483134469)) (node (lf 62125695688749) (lf 109963377180726) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096337) (lf 1071953478740197424) (lf 7584096337) (lf 7584096337)) (node (lf 130307497500845) (lf 891803990382641190) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9961593105864873558022) (lf 711654507528044572) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7010591510958326464662) (lf 7822320292945868685340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798001593970114710) (lf 7674593206973476683784) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905641320629) (lf 8707800060372300988486) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020038606860) (lf 954862082686738484) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12953575599) (lf 8855301942174068244526) (lf 12953575599) (lf 12953575599)) (node (lf 1827031) (lf 7969741114352389636108) (lf 1827031) (lf 1827031)) (lf 16510730430)) (node (node (lf 12416491657) (lf 138555109113923) (lf 12416491657) (lf 12416491657)) (node (lf 57730333745161) (lf 891797947497889800) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798663) (lf 9076590800270807924758) (lf 7986798663) (lf 7986798663)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3162487) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607917) (lf 16644571200) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134419) (lf 972886381565771846) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 891809487940780080) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 10134659219) (lf 878296495940796446) (lf 10134659219) (lf 10134659219)) (node (lf 16711622839) (lf 8855220868584682405918) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930389) (lf 972852292208853000) (lf 136904298930389) (lf 136904298930389)) (node (lf 9298276040563618382004) (lf 9076861052532334362712) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15101075613) (lf 1008911880586788928) (lf 15101075613) (lf 15101075613)) (node (lf 12953526449) (lf 1116998272784269364) (lf 12953526449) (lf 12953526449)) (node (lf 876645) (lf 1044912086343778316) (lf 876645) (lf 876645)) (lf 3449251)) (node (node (lf 11611234443) (lf 94568603549726) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 972862741059141644) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 8560036937906308562980) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3260741))) (node (node (node (lf 13490004103) (lf 10469531676) (lf 13490004103) (lf 13490004103)) (node (lf 33538661720085) (lf 14227767374) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854716114) (lf 5460866824533992112136) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 111225344864161882050265136) (lf 9002983982254581809200) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 954848892909928580) (lf 1134996726899245086) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564827) (lf 1008893184392675358) (lf 1564827) (lf 1564827)) (node (lf 1728667) (lf 9002983960264349253640) (lf 1728667) (lf 1728667)) (lf 16577880279)) (node (node (lf 10773132750418740527108) (lf 112155421147203) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 47834058006599) (lf 8855401031261475225664) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892547) (lf 738671707312914452) (lf 1892547) (lf 1892547)) (lf 3277079)) (node (node (lf 103915728511117) (lf 105564659515436) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 792718756635082774) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016073) (lf 7969822192339821985828) (lf 16712016073) (lf 16712016073)) (lf 3408207)))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 1204359) (lf 1204359)) (node (lf 105015240155303) (lf 16644423726) (lf 105015240155303) (lf 105015240155303)) (node (lf 5436465229) (lf 936839992360697894) (lf 5436465229) (lf 5436465229)) (node (lf 132507057873069) (lf 9076770951952484466724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 918828891447050372) (lf 14228414548) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170178103) (lf 7895918118056491204636) (lf 65425170178103) (lf 65425170178103)) (node (lf 135804250415303) (lf 7674521149379438624776) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1044949469739221060) (lf 16577880275) (lf 16577880275))) (node (node (lf 7896026205551422750854) (lf 918841538044854318) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 7527172396562072010796) (lf 12685058205) (lf 12685058205)) (node (lf 16980353229) (lf 6493992581253686394892) (lf 16980353229) (lf 16980353229)) (lf 1024123)) (node (node (lf 12416508069) (lf 1080981565829988419) (lf 12416508069) (lf 12416508069)) (node (lf 57730333745223) (lf 1135043461646352496) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 6789140491931134230550) (lf 16443613413) (lf 16443613413)) (lf 3211559))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 4362477613) (lf 117659958689846) (lf 4362477613) (lf 4362477613)) (node (lf 132506252353741) (lf 972878684984377400) (lf 132506252353741) (lf 132506252353741)) (node (lf 8855504637150434525356) (lf 1062940778772856870) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 401417) (lf 878297595318222876) (lf 401417) (lf 401417)) (node (lf 9076653869361651826838) (lf 954848888547295260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348809) (lf 792708305771692040) (lf 53332287348809) (lf 53332287348809)) (node (lf 139104933028069) (lf 8707836089169320017990) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12684861581) (lf 900827140072210486) (lf 12684861581) (lf 12684861581)) (node (lf 12819292319) (lf 1117002670428192814) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018385) (lf 792710504794947596) (lf 53332690018385) (lf 53332690018385)) (lf 8389533793)) (node (node (lf 15637881009) (lf 98966515908636) (lf 15637881009) (lf 15637881009)) (node (lf 128107668906183) (lf 1062934733338279944) (lf 128107668906183) (lf 128107668906183)) (node (lf 16577798375) (lf 1044917583901917206) (lf 16577798375) (lf 16577798375)) (lf 3277113))) (node (node (node (lf 2617434119) (lf 3309943) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 117661166649416) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 1071965573368102982) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 1062946276330995760) (lf 7584211049) (lf 7584211049))) (node (node (lf 14161207443) (lf 864780749256523806) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 7896017198347805163550) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867454554312) (lf 7674737322161552801800) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 65428660084791)) (node (node (lf 123158188507292) (lf 1080971125838446656) (lf 123158188507292) (lf 123158188507292)) (node (lf 614467) (lf 1080962874132250676) (lf 614467) (lf 614467)) (node (lf 876647) (lf 8707754992490189996044) (lf 876647) (lf 876647)) (lf 3260681)) (node (node (lf 8633859947400709554314) (lf 109961766567966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1062926485121359884) (lf 13758980235) (lf 13758980235)) (node (lf 1621357445551784008) (lf 792723698934480932) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3211591))) (node (node (node (lf 106507) (lf 11544059948) (lf 106507) (lf 106507)) (node (lf 101716973740181) (lf 2031694) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098999269854716052) (lf 630578719186059272) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192074449) (lf 936849882932084792) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954862087519248516) (lf 810742495423397932) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 855787295240175770) (lf 1117009266424315934) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510321749) (lf 9003074032256896827400) (lf 6510321749) (lf 6510321749)) (lf 16577650871)) (node (node (lf 88255274414894044026257412) (lf 1008918479804039244) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 1135043458425126976) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925283) (lf 8560027921910960783380) (lf 1925283) (lf 1925283)) (lf 3440925)) (node (node (lf 6936768500368374268044) (lf 116559775957036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062970472298815690) (lf 1062934734277804054) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 936838887815807012) (lf 15906726091) (lf 15906726091)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651750) (lf 12080234548) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223439) (lf 1071947981182058534) (lf 6510223439) (lf 6510223439)) (node (lf 139104396091621) (lf 9076861023945032040484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 253963) (lf 15033172035) (lf 253963) (lf 253963)) (node (lf 65424633159703) (lf 7895981168451274506268) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164759) (lf 7305649318299359805448) (lf 135804116164759) (lf 135804116164759)) (node (lf 2007157) (lf 1107999865461932100) (lf 2007157) (lf 2007157))) (node (node (lf 221203) (lf 1080959575597277230) (lf 221203) (lf 221203)) (node (lf 16980091037) (lf 7896125292435443646508) (lf 16980091037) (lf 16980091037)) (node (lf 6510338127) (lf 7969732107153134878732) (lf 6510338127) (lf 6510338127)) (lf 8389566573)) (node (node (lf 11879637129) (lf 136354475016259) (lf 11879637129) (lf 11879637129)) (node (lf 57729796874309) (lf 698140414741495816) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 8560027923010472411158) (lf 1892455) (lf 1892455)) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333678124) (lf 138550679928886) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131956429430988) (lf 1107986673805738040) (lf 131956429430988) (lf 131956429430988)) (node (lf 62129856700463) (lf 7969885243834116915238) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 5435924489) (lf 85767142006812) (lf 5435924489) (lf 5435924489)) (node (lf 1405158271937331252) (lf 8855446047466539712540) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1549287205854937160) (lf 8560081958509419560968) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 136905641205941) (lf 9003056051943247773766) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1302559) (lf 963870381587324982) (lf 1302559) (lf 1302559)) (node (lf 1564831) (lf 1080959575597367342) (lf 1564831) (lf 1564831)) (node (lf 123710025179345) (lf 8560081960708442816524) (lf 123710025179345) (lf 123710025179345)) (lf 211114554949696)) (node (node (lf 1044936280432230564) (lf 112160655638556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 119311039013001) (lf 698139315498287116) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911047) (lf 9076843001849941131286) (lf 16040911047) (lf 16040911047)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 16308953267) (lf 138551887888456) (lf 16308953267) (lf 16308953267)) (node (lf 64327135043605) (lf 1044953871208480856) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129856716849) (lf 7674737344151785357360) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801122323) (lf 86866653634590) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 9297978755151535980574) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 9002902895471056437256) (lf 1827037) (lf 1827037)) (lf 13798700558169410289718)) (node (node (lf 319523) (lf 1135012670153392192) (lf 319523) (lf 319523)) (node (lf 1728707) (lf 963870381587415094) (lf 1728707) (lf 1728707)) (node (lf 942147) (lf 8707908114877520871436) (lf 942147) (lf 942147)) (lf 3244303)) (node (node (lf 59926672416781) (lf 117658348077086) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 698140415546802196) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803301) (lf 8560081973902582349860) (lf 136905372803301) (lf 136905372803301)) (lf 3342663))) (node (node (node (lf 13624500363) (lf 12080930868) (lf 13624500363) (lf 13624500363)) (node (lf 101716973625493) (lf 16644735060) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426915254295) (lf 8559919828922833928200) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 7969885253729721565240) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10256632915856606773254) (lf 918841537910636588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362575901) (lf 1135043456143425566) (lf 4362575901) (lf 4362575901)) (node (lf 6241820749) (lf 6124985642184786214924) (lf 6241820749) (lf 6241820749)) (lf 136905775554745)) (node (node (lf 12148056197) (lf 117653516173379) (lf 12148056197) (lf 12148056197)) (node (lf 963880284776317062) (lf 1135043458961997896) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 7674638249566820237332) (lf 7315726437) (lf 7315726437)) (lf 3359007)) (node (node (lf 8707709974640019669132) (lf 16644407340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062970472097464460) (lf 792723704772952100) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1071986469458493610) (lf 7674737337554715590692) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3539285))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 109962840309806) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 1044925280483049499) (lf 5302214727) (lf 5302214727)) (node (lf 62129722466349) (lf 7969930278730879074340) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 42334217805837) (lf 13423108168) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 138552827412566) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038939215151126) (lf 6493920521460625080328) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1085498367650955440) (lf 936857579513495620) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 118208171532435) (lf 1080971124496269356) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 7527082324569524437036) (lf 8389107757) (lf 8389107757)) (node (lf 15101305045) (lf 8559955859918876213260) (lf 15101305045) (lf 15101305045)) (lf 136905641238713)) (node (node (lf 10846928735012479320070) (lf 138546787237955) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 44535120453701) (lf 136353803845710) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 7674737328758622568468) (lf 7315693605) (lf 7315693605)) (lf 3178789))) (node (node (node (lf 1409359877) (lf 3473761) (lf 1409359877) (lf 1409359877)) (node (lf 1450033) (lf 16644472884) (lf 1450033) (lf 1450033)) (node (lf 6510223437) (lf 972874286937866288) (lf 6510223437) (lf 6510223437)) (node (lf 132507057627309) (lf 828753595465138214) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 647199) (lf 2031811) (lf 647199) (lf 647199)) (node (lf 135801968418967) (lf 8264961085922410414108) (lf 135801968418967) (lf 135801968418967)) (node (lf 9076798002144061571222) (lf 6494001586253917896712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 13724936101521842143284) (lf 1108015258624950340) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1286173) (lf 819754092724666420) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 1117024660526858284) (lf 4228309039) (lf 4228309039)) (node (lf 15101321431) (lf 6494001588452941152268) (lf 15101321431) (lf 15101321431)) (lf 139104060407996)) (node (node (lf 12416589989) (lf 1135039058432458864) (lf 12416589989) (lf 12416589989)) (node (lf 57730333810761) (lf 792708309462679560) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986864231) (lf 7305703369191469744150) (lf 7986864231) (lf 7986864231)) (lf 3359023))) (node (node (node (lf 73735) (lf 3482023) (lf 73735) (lf 73735)) (node (lf 132504104607919) (lf 117660629778496) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430150867) (lf 129752774836292) (lf 14430150867) (lf 14430150867)) (node (lf 16175194287) (lf 9002983976757023670310) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 136349911375900) (lf 3422724115) (lf 3422724115)) (node (lf 12416639157) (lf 7084333437505344225310) (lf 12416639157) (lf 12416639157)) (node (lf 123709622509769) (lf 7305739390291907379208) (lf 123709622509769) (lf 123709622509769)) (node (lf 134705544077493) (lf 9076861048134287851600) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12953313437) (lf 105558351306816) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 1135043457217167406) (lf 12953575601) (lf 12953575601)) (node (lf 15101272273) (lf 8707691942095406694412) (lf 15101272273) (lf 15101272273)) (lf 3285391)) (node (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 85221546950668) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1908841) (lf 7305658340891777351716) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1122313) (lf 3178881) (lf 1122313) (lf 1122313)) (node (lf 31339638464533) (lf 131955086458956) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470319253) (lf 1108015258624950299) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584161841) (lf 9002947953457562779696) (lf 7584161841) (lf 7584161841))) (node (node (lf 117110136348821) (lf 1080950779504255006) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548443) (lf 7822338308443889827870) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 9002947931467330224136) (lf 1827019) (lf 1827019)) (lf 16712130775)) (node (node (lf 1466531) (lf 109964249645128) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 963875879145553984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 6125057704176870785044) (lf 1876131) (lf 1876131)) (lf 3195157)) (node (node (lf 90673421238059478307602444) (lf 95669054717996) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344237589254090412032012) (lf 1062934734143586324) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803273) (lf 828752495953510436) (lf 136905372803273) (lf 136905372803273)) (lf 3490125)))) (node (node (node (node (lf 1335429) (lf 3293529) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 117659421818926) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 792724804284579878) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 9002947946860493013028) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 112711552966797) (lf 1335374) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002857885867424645268) (lf 16644964464) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 8707529810309797806088) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577896691) (lf 1098987168514752580) (lf 16577896691) (lf 16577896691))) (node (node (lf 963870386419851410) (lf 864786790463569966) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12953559197) (lf 7896071249239915102252) (lf 12953559197) (lf 12953559197)) (node (lf 14832804045) (lf 6493929530858903093260) (lf 14832804045) (lf 14832804045)) (lf 1121531563521933496)) (node (node (lf 12282355879) (lf 136353669611587) (lf 12282355879) (lf 12282355879)) (node (lf 48933703852103) (lf 138555109113934) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906709733) (lf 9076861015148939018260) (lf 15906709733) (lf 15906709733)) (lf 3309861))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 4362477615) (lf 112162400469046) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461298487368) (lf 1098975076504469552) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 139104127393965) (lf 936839987327434790) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 106505) (lf 774708756574732316) (lf 106505) (lf 106505)) (node (lf 9076653869361651925158) (lf 7822338307344378200092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (node (lf 139104664576213) (lf 8781587036667273412678) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663780156267462668) (lf 963869282075697204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 1116998272381616174) (lf 12953575583) (lf 12953575583)) (node (lf 14967038111) (lf 8560036924712169029644) (lf 14967038111) (lf 14967038111)) (lf 16510599358)) (node (node (lf 15637880997) (lf 86871887822876) (lf 15637880997) (lf 15637880997)) (node (lf 119311039013063) (lf 936833943771676680) (lf 119311039013063) (lf 119311039013063)) (node (lf 7986798631) (lf 891795194289618966) (lf 7986798631) (lf 7986798631)) (lf 3424567))) (node (node (node (lf 188423) (lf 3211639) (lf 188423) (lf 188423)) (node (lf 16174817457) (lf 138551351017536) (lf 16174817457) (lf 16174817457)) (node (lf 8929188018558074372242) (lf 1044943975603830854) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1974385) (lf 936845484885573680) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 783713201077731358) (lf 12013707411) (lf 12013707411)) (node (lf 12953526453) (lf 1116988375703076894) (lf 12953526453) (lf 12953526453)) (node (lf 136903762026697) (lf 1044909887320522760) (lf 136903762026697) (lf 136903762026697)) (node (lf 9150688575524852891828) (lf 9076861061328427384936) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 12886196380) (lf 1008911876090257472) (lf 12886196380) (lf 12886196380)) (node (lf 869299194305118384) (lf 8265060178308352278580) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942181) (lf 1062926485121695756) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 15772000427) (lf 95668115193886) (lf 15772000427) (lf 15772000427)) (node (lf 5302231115) (lf 1044912086343442444) (lf 5302231115) (lf 5302231115)) (node (lf 13282160193960349040712) (lf 8707610890496253411364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3293509))) (node (node (node (lf 13490004101) (lf 10940039198) (lf 13490004101) (lf 13490004101)) (node (lf 64324987297813) (lf 14362001486) (lf 64324987297813) (lf 64324987297813)) (node (lf 990910679573217428) (lf 5534653800828964536328) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107241) (lf 9076770958549554233392) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 954862087519248530) (lf 1134993975838007326) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1466539) (lf 1080950779504345118) (lf 1466539) (lf 1466539)) (node (lf 1663131) (lf 8707908112678497615880) (lf 1663131) (lf 1663131)) (lf 16577880247)) (node (node (lf 10773348927599370608674) (lf 954875276826345539) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 56630687899719) (lf 1117010368217661504) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892515) (lf 7305649324896429572116) (lf 1892515) (lf 1892515)) (lf 3326231)) (node (node (lf 130304007577741) (lf 109962706092076) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871693) (lf 828747553654112278) (lf 130305886871693) (lf 130305886871693)) (node (lf 9150666052579048063176) (lf 8560118002699601379364) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440975)))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1335431) (lf 1335431)) (node (lf 131403519221927) (lf 138550143057966) (lf 131403519221927) (lf 131403519221927)) (node (lf 53331750412361) (lf 972868789379727398) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104127639757) (lf 8707908128071660404772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918828892453707914) (lf 14227767363) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 1116979579475705884) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441649815) (lf 8707538817509052563464) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1062963868517138500) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 95662746656814) (lf 1269787) (lf 1269787)) (node (lf 16980091061) (lf 900814488709169196) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 738667309266403340) (lf 16980353181) (lf 16980353181)) (lf 1007731)) (node (node (lf 11208532105) (lf 136353803845699) (lf 11208532105) (lf 11208532105)) (node (lf 48933166964745) (lf 96767426125872) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676901) (lf 738672806824542230) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9463472261) (lf 9463472261)) (node (lf 62126769446957) (lf 123157516910646) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353737) (lf 1044936279022436408) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368015970476) (lf 1098969576328691750) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 663561) (lf 864776894858919964) (lf 663561) (lf 663561)) (node (lf 9076653868811560468630) (lf 963856087936253980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332425) (lf 7305703361494888349704) (lf 53332287332425) (lf 53332287332425)) (node (lf 139104933028053) (lf 9002983994349209714758) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14832345229) (lf 918834384642531382) (lf 14832345229) (lf 14832345229)) (node (lf 1564855) (lf 1117004869451481134) (lf 1564855) (lf 1564855)) (node (lf 53332555800657) (lf 7305703363693911605260) (lf 53332555800657) (lf 53332555800657)) (lf 8389533761)) (node (node (lf 15637815433) (lf 100066027552796) (lf 15637815433) (lf 15637815433)) (node (lf 119310502125705) (lf 1071941932593037320) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257863) (lf 7969885235038023893014) (lf 15638257863) (lf 15638257863)) (lf 3309881))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 123158724870216) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 1044949473161969744) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913457) (lf 1071953475719954480) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14161436819) (lf 864777994370547742) (lf 14161436819) (lf 14161436819)) (node (lf 1116998273120780468) (lf 1116991674238009374) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 778323) (lf 7969885227341442498568) (lf 778323) (lf 778323)) (lf 1684411689229664342)) (node (node (lf 15033958558) (lf 136352328081472) (lf 15033958558) (lf 15033958558)) (node (lf 680003) (lf 1117009267900710964) (lf 680003) (lf 680003)) (node (lf 942183) (lf 8707800028486463782924) (lf 942183) (lf 942183)) (lf 3293449)) (node (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 1062934733606715404) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145191) (lf 7305703376888051138596) (lf 16175145191) (lf 16175145191)) (lf 3227975))) (node (node (node (lf 352267) (lf 11677319203) (lf 352267) (lf 352267)) (node (lf 99517816152213) (lf 16912449614) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 7305541231908302716936) (lf 1761367) (lf 1761367)) (node (lf 132507192074417) (lf 972878680487919672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 864785690951942188) (lf 1237015) (lf 1237015)) (node (lf 1548349) (lf 1117010365935960094) (lf 1548349) (lf 1548349)) (node (lf 6510321741) (lf 9076861008551869251592) (lf 6510321741) (lf 6510321741)) (lf 9150697582724241866934)) (node (node (lf 12148121765) (lf 1080976068271767619) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 7822338331533634011208) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990819) (lf 9076536755975767752724) (lf 1990819) (lf 1990819)) (lf 3473693)) (node (node (lf 8707709976289488486564) (lf 117659287601196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 990906280989769868) (lf 1071941933532561430) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943819) (lf 972867685371641892) (lf 16040943819) (lf 16040943819)) (lf 3391829)))) (node (node (node (node (lf 1335443) (lf 3318163) (lf 1335443) (lf 1335443)) (node (lf 1071953480082866342) (lf 116560312827956) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 7583965263) (lf 828759098861748272) (lf 7583965263) (lf 7583965263)) (node (lf 132507057823949) (lf 792724798446108710) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 385035) (lf 16107462768) (lf 385035) (lf 385035)) (node (lf 93696104730989123407855638) (lf 8264916049926136627228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068487) (lf 7674584199774221926408) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1044953867785797700) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 136351119335470) (lf 1286299) (lf 1286299)) (node (lf 9298023808193998979228) (lf 8265060173910305767468) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6510338079) (lf 8560027917512914272268) (lf 6510338079) (lf 6510338079)) (lf 114852565098911132447113276)) (node (node (lf 15637815463) (lf 1135030259721961539) (lf 15637815463) (lf 15637815463)) (node (lf 44535120437257) (lf 738675560167014408) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 9076536757075279380502) (lf 7449944167) (lf 7449944167)) (lf 3375405))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 11879702701) (lf 109964048269376) (lf 11879702701) (lf 11879702701)) (node (lf 131956429430984) (lf 108862053597252) (lf 131956429430984) (lf 131956429430984)) (node (lf 61030076637231) (lf 8560181054193896308774) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 5436219405) (lf 963856087936163868) (lf 5436219405) (lf 5436219405)) (node (lf 171527639580724) (lf 1117024659453116444) (lf 171527639580724) (lf 171527639580724)) (node (lf 1549291054346977352) (lf 8707655911099364409352) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 136905641074869) (lf 9076843028238220197958) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10551960982613777399830) (lf 1080963973643788342) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 136351119425582) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 8707655913298387664908) (lf 15101321425) (lf 15101321425)) (lf 3162371)) (node (node (lf 1044931881714614408) (lf 10469621788) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 128107132035209) (lf 698140415009931276) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911015) (lf 9076861016248450646038) (lf 16040911015) (lf 16040911015)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 13690847308) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632900) (lf 1062968269717995608) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584194665) (lf 7969885249331675054128) (lf 7584194665) (lf 7584194665))) (node (node (lf 46732801187861) (lf 954849988058832926) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558540946620442) (lf 864777995108745246) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810643) (lf 7969930263337716285448) (lf 1810643) (lf 1810643)) (lf 1684411688424226870)) (node (node (lf 352291) (lf 1135012667535679552) (lf 352291) (lf 352291)) (node (lf 46734412161093) (lf 1117015865104793654) (lf 46734412161093) (lf 46734412161093)) (node (lf 106994141370981130044981282) (lf 8781695091172493295628) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408145)) (node (node (lf 59926403915789) (lf 123155906297886) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 747682760227078164) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 8707655926492527198244) (lf 132506789388489) (lf 132506789388489)) (lf 3162443))) (node (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 134702591025301) (lf 138552693194836) (lf 134702591025301) (lf 134702591025301)) (node (lf 65427317907527) (lf 8707493781512778776584) (lf 65427317907527) (lf 65427317907527)) (node (lf 132506789224625) (lf 8560181064089500958776) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10256777031044682629126) (lf 94568939372588) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094074925) (lf 7084333445201925619756) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 6493920523659648335884) (lf 6241820701) (lf 6241820701)) (lf 136905775456473)) (node (node (lf 15369412773) (lf 123151745400899) (lf 15369412773) (lf 15369412773)) (node (lf 1035937878814244998) (lf 1008918473160114252) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 891794094777991188) (lf 7852597349) (lf 7852597349)) (lf 3408159)) (node (node (lf 8707709976289488437388) (lf 138550008840236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1062970472298815628) (lf 828752501791981604) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941613) (lf 7969885242734605287460) (lf 1941613) (lf 1941613)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p24523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40ba33ec66f0cfa40cc70650398be6193281bc79b204d40d633785b30c9918fe2d8815d031208041a9863ea06311dc1488110a057075c31a463f8b6a408c2b8868b0abe18fc706866f0c993ed63a9885d0f9640c46fa835100560d9c1b28fff08ae40ac22883e31c1e35c47088d1b04fe0a7401e8fb51b3540ce1028dd8a0570d448155031809605743a9875710ba207c3e5879b031615642d78e111bea40ae01583671ffe115c8158e0f04fe35c2817d02b1be91b7e14882970dbe3e5e2508d9a8dbf16dc37b868f205d1b6e7cb87ca8aaf1b7c2ab86daa05f383c6fa902d80563ffa815c02b06ce3ffc2288e0f0b223eca814c15d0b5e0a740c5502782ba16c40c5501f8b6a16c40ae83530ea61d643ab901f10ba1ef440f8677105a1f743cd8e0d204617c4345855ea04b080c0c4502386a605742d8818b06ee0a4423b86f6a03f16c40ae83530ea61d643ab885d0f7a207c41687dd0f360ddc0c484770402407c37b50218fb6403c0c4501f8ae21a2c326855f0be2383280ec3430581406e098803d1ee516b61a985ad08f20dda80cc65f0b99405e0d98dd89f8b05747e24ff59fea1e7280ac1ed03d20bd2809cf050fa9404613f80f0a01f207c3cd500b8fb6402c2e5500d8afa1742805c81f107140262e88fa3200f3e1c4185005854a3842801c02b1be9400610281889fff0d442c484ab88aa0d9a254c4a909ca12aa7fec0651e353fee22384a69ff3115c1b3428f86a2015c1c584811fd20a3c080400380920404001806a9fef0a747ef4ff58f7a20ec2e64ff3870a3fc62e88fef8b0237d27f6c34d029d0a3e14787d89fd711ec52a4fe98b5a12041bb4fe79f8e01347f2c8391fc701ac7f0c81f0ead0ad62e0805f07010ace15982e905693de60ad8f789fbf05747ea475d90a21d727eec49707013f6e004810c9fb305740c48fd79f3601aa7eac5a500aa062a7e9c68f0dfa1bda7e8c35906f50a3e421876c85170a3c171828a820b0ccc082802303a2086a7e7c49506f53f3626e8113866e1cba087c113002a043a368c6e91e9d1b3606680ea8c731b442b286cc8c6f18e42b186369f970b843984fc9886214241ff47a3908e1e8a7e3c5a30ba13f163c987d3031202a47d24fc385560a940de4fc1866a0ce40c84fbf86660ab27dec0cd02192dfe20f842d08522dfa7ddc08515653ee63de883a9f6f09e4075417182b600b40ef81709f6b03340784fb38d1e1b3a7d8c5c303213d961968f648f5f21643d74faf83ee07fc0e680929f5b049408f80928893112434d484990ba212213ac27501d53eae14c818a9f5308043264fa7802e15e27d2c5b11f470d4c1ba4fa186a601641bb4f9f8096016466e484b8f1a210c4254f9d82c616fc2bc4f9b9dba1d427ccc1ad03e93e5e42e87529f2b21443d44f938b9e06247c8cedd10613e3e3e9885b0ea13e360e5821a8ff321643fc417582b63bfc0ba4f8b86a20d927c4c02d006a34021b9c35306e53e1e42d87d29f0b138c27783f69f07056c0b84f8180b601c27bfc21b0c993df61a88581073a0d927bdc64d03960bd2348c69109e13de61338583006205ca7bbc581074217427bac2bf0f26216c3d846c58d8a1c927b9c0cd01d9026e298833d0e61025e04b800b01353dc628783f69edf14b437a872e9edb0cc47b5c6e10e5d1abe36086af0af13da619885290e5e16ec188850b0e4e17cc07a4f678a523d8a7b2c1cb048208827b1c3310e613d862438f5f8e9a1e027aeca89151a1cdc5244f5b8a2a1c9a07ac7250e4e1a3c2ca857881df03bc00680f48e8b001c3a287429eb317dc1eb4f5580c63d527abc6e10e5e139434d4f27800a00047934f5586b212842e083829ea70cec3994f518b0605c23a5c3590e953d3e19b872c9e9b12541c0484d8b3e19542e94747861e05423a0c7b10f6a1d043a3884d106e3d2e36e854f0ba13ca600280011e513d2612e82f49e8f0d641d885b707013d163c487b29e87216c4184f4183ae094279fc0cd02213cf642187b49e77111c2784f3988a212f279bcf330ba13cd642e87669083216c4204f338f1220ca798c81f0f9d1e2642e87889e5f1d141c1880b08ee12f2796c68f0ded3cae1d887918b6e3c8a3a5c497075e0e0210ac74b0f21084610a821105e93ca62c085d11df20d9a793c4bd1df60d9a5abc843101909ae1358b569e4b0d641be4f2386b20dfa78dc3591e353c86196834e9e3f1d3c3c14f1d832216fc2e187329e3717141bf4f1982c6064278bc0cd02153c564e9814913713c4e287846e9e231704787c359070526be0a5814d135d3c361ac85c507053c2e0b185c503213c26284843107ed1fae43287ea8ed3210c3b4483d90a220f2783c50907ed21a642888689e0b21743e54f0390421ffe43287fe8fe31dcc411474f8e9e1fc23d0c8610f411d363a688029e03090c1a74eff8f9e207c3c74efd8a2a0ff277dc7cb10ba202a3d5c7ab10b21dd277cc7cb10ba20ca77bc5f30c653bd62da85ee908b1d3c4224ef382ca059c17a4ef18f26216c3e44eef87aa13c2770c3211dc13bb63e0877390c21dca775c177062607d2774c35b06ba13c2773c3ed09e13b9622284869dc7072c18982f49dc3094c14f4edf8f0e3b7642d879290571d04415855e8f4f21943d34edb82fa070276cc7bf0efb21943be4ed7862607da3afc77310c21d7a76ac3d307e9) (q (ReplayFast.packedGroup 6 0xa5c7ec8e111fae012c7cb879d0f7a215c2d787050bb13f665be8c9f1c12040c37f8fd79c0e0e8c6fa4fc5870a0dfa5bec1431b9237ac64f810506f6018c6cd829716fa0acc51d4b7d820638246fa83a31c0e04142db8359070a3f3a1bdc10502060e143c88e088287382408285b706b2040c1c2806506fd04167048105193e06e41bd81431bb11ec619f814e86f7041464f81b71c11050e6f58143020a327c0228dfd00b6366c02e8dc904d61e4c42d87b1052e40720a1cdfd06f638240dc81428be307742c283e30be11ee61c2807086f737f4704837b020a06dc64f4105820a37f21bdc37b20aa327c6ec8103070a02c431f8d1a8f6f21943dc82de820b0414081437b9c1206940a1c103193e04161c68df48207382408281030286017c3b58c9e8287018c02f80651b92327c6f580450f6e366c00c81430b5e384437385ed0b6e0dea3dbcdc91bd6366c14b80b51bb2050c2a585af0b563844706867716fa381c6fa802b00d61d4c3ab885d103e1f2c3cd87b7205d2df62db83b5092a17bc2b285910b1e1bdc7078e0b066e0ab4171871d0e462df20a1c29702ba41140c54103820a382408181b90285269606284570066038a3b5c0b5208d050e70481050286372464f8103008a37f4801806b0b621d5c40f879b208e0af60ae90248553023c076418d8262346a0a1c1a3020737f40a1805d1b9216c40ae8deb00b6366c14b8353008a0aa4703847b06ee1f6c3ec881f10861e6c3b6818d014a040a154c05d00b60f046e48deb1b360a5c51681b71bb2080c3b58a06828737ac6fe80450012327c15e8e07134a37242d882a91b3602bc7e28d1b10b61d443d8806b004e35c409881430d9a0cfc7cdc26105850aa623d82a8934b414c64f42bd9bd6011480182bd00c237244d286ff1c223f5c7cb49a5a00616c41a98fd900d60804101820d0eb21d5c6ec8e0d0f7a207c33b85b30fba1e6c1bb8f97204e11dc70882910c9a15c437b42bda00637ac0228d9b057a41423b3c58f0be619bc31a44ab8b52102c7d142a986a60aa215ec06b1f3609aa154c5b1207e09ae14b9026820b38242558c9f08ea12ac64f8e09037237f46f587671b360d4c0d281b71b9237640ae80590b62415c03883c10bca17b42ed85eb04d60aa423b8dc900b203340888291204e1e743de87dd1f4a1e4c42d87b11f7a376405480b11a3604c43668261057a08ec4d089a5020a2d12135cdc90b6201640ae8dd906a609ac154c3770fb6207c3cd902484d7381c6f58dc90db2384423b8dd904d6229c54788a30d1e15e411986f7142a0aa40e986490439415e01b80b11a351d9e02b8353034a37242d8829720b2409c70887950f3a21743de87cb0ece1f741bb847708f6381c1e086ff09a601c42288025007200dc6fa8d711a360d8c062808301c109ae7038df51ae2115c6f58e0f051611c4135447586b216dc1dc837e88e311c426f847490ab115c01984bd1016203c42e881f0f9621541b3854f0db941366b89041807201c236cc0590db1401623b8479200a044281fd00f06ed3efe2b1864c8ed73efc19982ef85de086a33ec2e5043518fe01b80708aa7216c3b544ab9c12410431f84ab2006154c2a581a31b92012c0358757103e1e6c0c4867d207d41066f59041200612ac8298dc9009601ac3ab881f0f363e5c8268e10a083011c255863f2082366c82b8e11200601ac3ab881f0f363e5c8285057a00616dc2a9854b094237d42c48e0f0d1e1bdc14882ab1b92012c82e50418956400c024806b0eae207c3cd904120a3414c6e450418aa6152c80fc29703153eae23590408c7f37f482884ab0a96067c6e490030c7d1b662d6900f1f2d18fe026905700d51766707868d0db112ae31f90511f5617646f5870b0e0e381c2558e0e828700f40988f73029e056428381430a9112ae801806b0ea621743e584aa9f57012c0cf8dc89f2f05747d545d9a0a218fc2f685d9033e37240ae804b203e37f41ac83811f2e400c03587530eae217440f87cb0f36062c2d78e110dfe1be470384ab1c1d3e5e14c82971f2e384280fd051033e372402585b11f8a216c3a8901ea08b400c7eb45f18be2182a080c0c5020118fe02390531b9218fc7089003016a37647eb9044a0bf09ec17a50458b5e0574822818a9fbb16dc1ac8fdca0bb3f5c0c544698a8611a426a4fdd876a3f722b6c56d0ade008a82dc0af1a3541661a9829d1fd2409c807d00f0fb5415e3a88f4d90b63f1236fc04d00d518fe828819f1b9206d46f5863f1bfa400c36f463fa0a23d340cf8dc9009618fc80fd003009601aa31fc7530eb21d5c42e87bd103e20b43ee879b0c7e3e927dac01b001a02427a6ce0b20a6372480f8dfd20063d34703804b0dbe3ed46f546df9e9a381c025806b0ea61d5c42e881f0f961e6c3db86de8937126c2784fb59f6a01aa82ac0670375407e70590531b92012c05a8dd9203e40de801806aa03f1d5c80f881f052240da7a6c3590b6a0ed47a65053833e414605a8dd8a09f0c44391504d8df24102825c6e10af1412602685aca08f06d46ec5045853206d46f550438cde40e2820ce0f0b1237d281fce0b0b0a37d281ec85d105a157a81dc03d026201e40f48090895737d41a8802b095519f633e82010b6e06d46ec8205207238327d5c5af1f5540ce2f986348dbf1b7c817c04b02ba0afc0c582610ab2) (ReplayFast.packedGroup 6 0xc0c686d5020603343a1805d0b460d4c2e88831106e216c42187d30f6a0ddc23b8111031f0a440c782c1045e28520c6c18d08a637220c6c0030342000c3a18deb0b86366c001805d02c61b5408185a306a617444198831106a20dc42e885b10a2210c3e587d30f521ed47f48e111f720d0c16182c104c20a447d88201047a41042678df501de06341b2c02f010a0d922e1c00300ba170a3a1c19d1bb1170e36a81030b46170c2e846d59fde040a2e1c103019a000c01c85a306a620c441b885b10861f4c3da837708ee044414882bf04c203c4267904081bb37f4081828f01b912660ae82050cae3e4a243cf910b9d11fe33385ce81bb03746e484531bf9116e04d89e288a7040c2d18df50b020dd67e38f4d1061037606e83678342000a06ecdfd01ba381c6b88103072a168c6fa829580663ddc77c84a081bb03740818dfd051f0e2c6fa40dd895e37ac6b881031bfa168c6028c01051e37d42c080dd1b9207247e3829380660d4c419883110ba216c3e587d306ca0d9c1bb837508b6114c29083cf09b6200c24341c99f2e057e7c885d081bb35c41478d9b1bea37ac6fe80330206160400185a306a63014600819d1bb2126470885d1106620c441b885d10b6210c41687cb0e861f4c3da836506ce0ddc1ba84fd079e114c23f84db103620a43dd834305820b0c14982950daa099406e82df02be001c0e4855e8933000c0ce81030b8e12647e185c30fed0a3e6f58dfd00061db46e4819d051d1db6081901f1e961e72147cd71018a37ac08185a306a6171c6ec81bd1bea1604019828f1c221db42e187f708ee0ddc43bc7db103e20e47e347f78066040c2c085a306a61744419885d0f960d9c22e8c9e8edb35c406281030b460d4c148818f0fee210c3b680fd014e02740528fa310ee1d143ea4c9f9c1e1bec796428f85360a3a3fbc1030b4620dc7dc85ce8edf405409a80908007327c0818003074a37d23abc6550b991bd62e08fce8c7b0194791414390c21fda001cc9f028637240258c9f0006381c0a18dc9020616947054143a0a2050a250c3510b023fe20c8c02b00d5050e64f8047203a000c7038c9f0206050c0c884a11c2216847054191a03a040c2e3819100ca07020c8c1430206000c7038deb203a327c6cd876f1c2218f42e08e091bb21d5c2cf85a51c1a372410b86f503211d5e70581028c7b040c2e381630381050e0018e071c12376464f810302863fc431e8e110b421d5c7d5806303363cfc6e4829102ba012c0c590378f3a1ef441d90009f57040c31e8e110b42000c7038c9f1bfa01347d54757828638246ec8c9f033637240258ff1193e000c703863d1c2235c481b8dfd00c60d640818fdd0eb21ef441d83830b7a1d5a81bc04d0b5a3e3c7ee463d9fe2050c7048dd9193e300c152863d1ae2033479f810f002600240a0905b026209d480a80908c7b050c7f882a51c12376464f81030c7a37f42e08fd30336383c6e4857f0b4a012c2e881051fb918f60138103009a3f9c7ee857f0c7a383c1518dc89fe3040c6cd90531b92169464f80031c0e0124705ce0b1be93bb677683449fb30d4c7ec42a38b860a8c7e94e0b80563f947bb484d8d2213c406a844e8edf11f43b74757909a383231ec15d0206168c1a987590eae1ef440f87dd10761e6c1ba900d0ba60624705864f040218f27d5c5ad0fb6207c41c9000800738246ec8c9f020640747d58477092a125c7088d9b0ede37ac001829d208d1dbe14d8003800616843b74fab9c12376464f81431f56012c8234fab8286407464f8103206e366c7f8905d1c2216847d58fdd1ae13fce0ae820d03113eae03181031e7e0a441508dc902ba062c3ce87bd107617447f9857f1f56383c38484d2a0bb407481b8d9b00c6050c7048dd9193e040c2e082a51fa6066c79f8e0f1b9235c42bf85a5004e174477c905c9fe3040c3ac90530f7a372441d85a51fe141760318f3f1ae2040c2e08fd31c1e37d42bf905788ba41561a88366a06f40dc0a1901d02061d643ab87bd103e20ec3cd90531b9216947fb8fdf1c220a442e08fd31c1e15fc2e85053a0a2050a822c6550b9d050e0a18047193d050e6f58143206f40dc64f4143993e011c80e83591c12376408187590eae1ef440f883b0f36050c03190451c2216847cb8ff31b9217141c05045820617042ec8ff30b3e169470690451b91205e0ae818a82871d5c40f879b0eb21ef441d901d06b2040c6cd901f1b9201942e288170702050c708501f82ba169480f4817902e4072828ce0903363762823c19b1b91411610b9024a0430574255820d2041407680e8dfc8c7b18f4706902f8b7640e2812c06102c60aac7d8501d993e013481b81030eb23d2e3de883b1fde3f1a3b7c83b10ae3d2a001c7bd0eb21dbc001500382063ee42e950019eee37d27eec02700d5205e2e08359102d3f6623d837690b30574800481780ca0e0a401c80310b2205a7ebc5a505793f162c0859f0cae173a7dcc6670205382605a8c9e96fb0194786476b8e3a2e521bdcef91f8d050e2d08ff2820b3ee43ac41039c1204142db835902060e140a1837b193d126e24f849a8d43018c7ee41439c121dac0a1460186b23f122ecc35900c612841c0437f8c021a820a1c1051c1216dc081838506b2050c1bdc05f06fd050e0a18dc91bd604140818e09193e2df41bd80631b36))) (q (ReplayFast.packedGroup 6 0x203e2e28294901b16dc14a47f380b2408a3f3cee910991f961cc8fe68fa700f43e944998b4a12620e4c5a5039116a62d490208fc30e5c7f547df82c63c72147c061051d17c632985f08fb7012c15e47cf80b24162135c05904d509d606782748f97033c7db47c782b63d423decf691ecd1ed64d78f1482570464095471f8e2a1c7a0b7c15b02dd05b60ad816c82e7056c0b9412d823204b2097c119025d04a608c812886c30d441b0436386a20d8a1b4c35106d11eb615d8ee0827f046c09f418782ba061a1bbc35306ed06260ae81888f530e8460047858f8e1e123bdc7c70ef51e7641487e68eb31ef43ac44ab903e12aa3bcc81f101d1d8e40f87da8ec3211c3f24757908e1d8225ec86109791d2e43087e0899f219426740cb90ca032a3a4c8650f591d0642188528e7f21443f943d190b60f42003c85b000d157e417855e89b7207426d45d99032136a267c81309b512f640a84da87a31f7c1e840cb8ec6032a003c73f000d12ae3a48006889f16c402c83d788063e8a1c1c5bd1fa10e0602984aa86fb01648134367872e41220b8c58702e10d7602c8fa486b714a47e542c780623e22161c35b1eb10b06031874a83ab05940ea42b586b60f5a09dc11f027506060b08180852b0d641c0425f82ce097a0ffc35d089d05160908144826717042ec4103866e3dba06ec0651e15000e0018dfd00a60372001c13303fe040c2e2800300b63c8a081c13306b2000c0ff805b020637242d2837d092e381c6fa83a1052a41320c5c3a1052904ce00181ff076e381c0c58dc9034237ac15a80cd0072171409981031bea16041c2835900b63d541c18e1108ee16842e88741106e0afc4218261101a3ce407842b580060edc703818b1b9217140818df5070a0d640ff805b1ae2115c6008f2f0f95062e08185a50266000c6fa8581076e381c1c281ff1eaa38440c58039019a0ad416084771e4e114422a80f11c1e098413f8deb0e820afa160c1ff019a000c01c8133020637d42c0838500b604442e88f29106e114442180f10f6a098416382bf1bd50ad608181d18b02057a0c5c1ff1eaa384408185a50266000c6fa858106a20edc703838506b2016c6b88c0110aa1f3c23b881f070620e42de85cb0f5238320afc5a502ba057c0c541338206000c6fa8581076e381c1c2835903fe016c6018291056a37240b185c51e1601bc7aa83831c2211dc2d085d1052a20dc6b88843019a3c5c40680231f8212f40e8845108aa3dcc0788e0f026609e417a42b5870a000c1db8e071bea040c0ff8f551c220a646f585a50522160402d82b51ae200e40668f3f08ee174441b8843101a12f42288455099d0ad61c28003076e381c6fa81030b4a0a520ffc003056a01746cd81ff00ae37f42e28f231b3607fc02b8dfd00060d9c1db8385056a067416041ff86ce000c15a805d01ba0b0c2e2860083f307e417281fe86cf0d9c15acd9b1b921d5c0818055056a37d42c083850b4a05743bc8dd90406057c0c44779800606cc3ab46d59ffe3bec26044cfa022383a16fc4db05be133c40d44a18742128215ac00300aa037402f82b5053a38442e08f22856b015406e86d51c0e0ad4001805f020616940d98fdf1bb21e743de883b10ae3c8c08185c10b7a384470686570dba153c2e646d58006015406e81030b4a1db4708829d0ef237647ef879d0f7a20ec00186d50206173432b882d1c191de60d98002856b0d6415a80028eaf366c6e4805505860e146e48deb0006015406e805f0eae1fdc7064757852e040c2d286d51fbe1e743de883b0ead0b0e3bc8e071b36040c6f582c31b9205742d28297206e3f5215ac47708fa0ad470847a98caa040a161c003033a0b0a1b2c05f1e450b0e06e85c50006017c79180dd0ef20b0608180031bea16041a88deb1bb2381c02f83430cce17544198835106e217442888430f961ea43da82c105860a441308f0b00de080411e81d706ca346c60087d31ae1300601984a08fa704c4075801b01211de600180dd02061b543b68e110b421de44168e0d0fa6372424c9016905b0edc401c05f0fef16f479147d3876e1eee02f8f1a8f2716840af8ff68ef3040c00180dd0eda38442d083b70daa017c6f581c91e3637223b6c3b706b2125415a45c38b46170c7a18fc68e871de416f84cf90521eea147c0cd051d116e13080f0831b1ef43ce40dd820637f40c68e07072a171c26781031bfa063470383950006168c1a9845b01ba366c23d83770fb6207c41c9003202d037622d81031bfa063470383950006037401c85a306a6016c066900506ee1f4c42d8809097a114416980f088b7116c0818dfd031a381c1ca85a306a637ac3a18d9b08f640fc80f47439bfa06347038103072a116c00180dd0b46016c06685c310b620c480045c382ba0d4c3c987d3031640c41bb44cf8786296a22dcdc91bfa063470380dd08b6366c08185a306a60e5423d84cf06ed116e7038dfd019a116c267c7db103e20e408185a32001116e001805d02060e542d1835306ee16b423b8e11051f0aac088418d81ba040c6fe828f0319114e01c8f8086eb00e40c7c05d00e1063636a818d1b92040c2d18374831b000c0c681a11bd50636001874308a6366c001805d031a1b5408185a306a61744418883710b6210c3e987b506ee3fa47088fb9151e063c4518fb1147603ec323845a88a7) (q (ReplayFast.packedGroup 6 0xa2eac3db1ef903f614b80fc8a6f0cdc17a45358a6605421b0c5ad08f20d82227c50b0e410d863ec8b57097d099602a901e813b09fc23640738afe0e1403680730bda0f041dc81b70bb606e4001882d000602e46eb8ddb1baa374c20186d904ca210c1b08d930522044437b80cd0d1e207c238845714f901ce0018073013a082a141c50708dd082e05c8ddc818f014440e409d80e606f42bf8003018e0e14105804f013a37046e3866908060a0a105c385076e20b402785a50416376c6ea85811eee1e4c0af88371bca0a445ab85c11fa6378c22a8d70818f01cc2bf80c700050f46418884c86c30144702881d1bc90b7e429866910c9031e1c280c7013a37046e386690806014c141c5a31bd90276105809d1bad031e0368385076e20b41058ddb018e3752105c8530cd23b742ea40c78b4a01442c08f770316057c41882911dba214c6c98f3f1ad101ce2bf8385000606cc03980c71b9a37bc132820b1c0109962018dc8841706cc0368385076e384c6fc88131bde373414b804f102e1e6479e8b57057e09840598d1f0a72130422884571aea072609880ee818f01cc2bf806d0006031c0e4859d0b463c3c6e341c99b8a160402783850ba220c47c381c907ae371a0e4cdc50b020e142e888331e0a1f3c68988350e7e01b41db8c011b96062c6b386650a7210bc1ec83db1b9e04c40f78096818f031c0d98de70b02169403683850ba21e4c4188df11f0e113c7888de8818f013c1c28861203d01ce2bf8385000601cc6ce8d910b4a07246cc844f1f0e20c40638d96839306cc03683851e223652039c57f00da01bc1c28003101a01cc0e48e011b9a37e41a9840300a6113c0ae8df510861f543ee8291031a04440c480c3019a35d4019809f0e89072600181c91b8e3714104c40300a6168c7d18f871062031a0e4cdf500a2000c10481110522072440b420980a2000c00d812301a603340e488170522043c04e8df31ade160401985d11066050478290151f160f6404a41c98f363b743b18831089e37cc063c665109902762278f8710b501ce40681b30afe01b40378385076e01cc6e18def1bce01442c0880f019a0444148815e80e70d6400181c9181237347098df902ba014441d809d021a044409e81410eca01cc03c80c71aea406c09880eb08a2095480a82f5012e0d2c14183d902b2386c299858909823bec1b040c785220d44028815d1816301c01984570eb602b41058209041a38643b787c90f9a3b740038f3d16ae205c06480c70aaa0afc2608265084e14dc29a83d105bd1dbe1b1905507b20f6c2bd8e1703de19cc81947658046059c3b78ef2813b37e41a88e131812006c06180d3019a03546ba803308ae02740a09015012a3c4c536409d9c1a049c09b80e108de1d944ed809d000d1ece28483f48eb71d6c3ae8f050f2e20bc82a41c98392372c6e2858117f630146b380cd1f7a406c0988111066a1144075829104c2095415f90150f66025c78283d906c130163d484570f9a3c145ab8833098210b42e94c01880a3c3c2de8dd0839301446008df70b0207247aa8e14980316940288c010b0207440c581c9052204440668f551aed30060288c0105323d546fd4c018b4a205c430cedd10b720c4703480d8afe0e14001880d10b602cc68c8d131a2e113c2c0887690b702cc68f483b880a3c3c2de8e18905f152c40b48138b3a3c3a406c0030afe01b41c2880d019a044414888130166344c68f805103a1204e0598d16901b15fc1db8003101a359c6b98cfb1ada35d42d287cf1e0a20cc7bb480f9bde16946b5480d8afe0edc00180b3180a347c68e88131a2d15fe417857f00ba203c001819d1c1230023e7c02f107515fe2bf882f10c2000c3e7880c902b162482a480d837220342018dd9102a20b605c8dc0902b014c4168dc91ba520364068c008f9f06dc2bfcd9b105e2184001885b0afe100c40a8e008aff37ac02781bd017237746eb8dc10b4616a4421844f0f9e37841488f871bca20c42dd8fd31bc615fc705c6650b9d37ae6cc84031bd5216e6cd882f10c2000c0d98e0b009e383c2018e011b8e37a42d2901f1dba20c420f885a9c1f20bc5294e0d829e09240484e0b80063664704c40314a5381e33285d29bfb376c23e8de4905f20bc6cd8003036e02e46eb83871ba937d62d285b11c0120be0018d9b105d37660298dd91b2137b67d190070ba537ae6c880511b3237664168d929b930a5c4214d6b9bce35ac6f7818b1bd9217622b885c9b3f13942a44b7988f62de26cacd9d1b2a365c6cf8d910b0201440e445d59062174e2ea854b0ba5366e02f8f249ae314e4260480d80be203268dc5310289327e294854898070f747c54c018172375a430c8611f0200dc00181b7017202cc68a48619802000c02d8f81006e0034088829110c2300c2018843180b02e40598d15033a344a601c0b31a31300602d8f24935f3be442648659f222132430cf25105f20bc700839d1be521764268581006620cc7829054902b371c6eb88150b4a214c76e883110b721346f948558b463e8a429c0511fad21462d28188909b16042e748478b7a0a52421c35d201e0df241dc3dd1ef920be1c883871bf120b62d88203103320641ae48298bc61bfc382869b0af1207e0298d691ace207622785b11037080c40cc7dd031a062240acdd70cd23802409c5a50315) (ReplayFast.packedGroup 6 0x20ee41d817298cf013c67b804705823b3c6b98e1d0b06319c768859f009e33dc0358fe1107241126bbc03d0262406c366845104c2116c82a4d7398ce013c67b804700d63b441608ecf0b3e3f846b988391ce2195c4268ea69aeb0fc47734d73809e33dc02382c11d9e3b443a88edd0326392c10688509ae33f942e74d6b8b0235aa633c04f18ce33da6b7cf05106641126b6c547087135ae82a8f8b1acf13f422283e90bb31d842ec48598b562162635c03d0121319e0158ea68583013c67b82c1181702d47384c0384d2300a604c0630f21301e2c68f8a9807162c0b949af8b1a300a432c3d30bf921867a282be907720ec07142c19da2067c72585ab009e33dc02581ab1c3a0b0433f8ff3009e33dc014879b1fc2216e035838510323b341d18ea69033151c21f42c1809e33dc149c0b71d8d05b67a0816c831f415c76940cd8a660562027c04f05260334760805f076e18fa066c0cd1d0a063c2d182c0831f0334742818f058306e4767418f90ca0b047388877031e017472588531dba20c423f418f852600dc038804f077a3b1c0c78ea68eb71e1c76e82bc88d719a41c885ce852720646b242098eb63e2a0c7c39d04110336027818f1c960a4c76783c1019a16c442d40cd88d60332417c02d03b23e0a235c46b10363872235c29303623b3a066c2931d9e063c72580cd1b7e0dd43ca878908d606c470e446b9d4e0b04738804f006a1eec0b98f831b1e098413481d91da6359423581c8819b0a4c76782c11ce2063c725804f0d423b0402c82bd0f2a1e2475381b11c3a1eec01a8d8f02e600e4066826104d220ba3ddc03304ce05ca1bac055052e205a149c2c11ce2063c725804f0b4a0a4c760805f076e1eec43b85cd10623b741ba80551b7e125c6cd43758b4a062410289ae85273a9c0c78e4b00b2169402784af18ce31ac2c0838b1f8e057c14b8dbf0526016c2e180cd1b1d063e02781a51d9e063c1c283b7077a3b0476382091d4d063e0cb8e1d031e099c1ba8d8e831f0694767818f00763a9c70e858100ba301c4308f1b1d81301e01a838b02e63ccc7e34861809e0e141db8ec11d4e3f1c01a88611065204e26e84a68f731e2441985ce8f2700d42c6881d04ce116e3e8821502e5013e76682c11ce21e4c76088131c3a013c0128039006e3a9c6c78d650712115c0ec881e809f013c02d87b91d9a013c3c98ec11026116a40dc58d1d4d116e22d881b1d9d301602c85b110b1207622b90549037016c1608e7100e206941df8e4b018e3b1a22dce1d0b460e542c1881b103a3a142e888331e0a1e247bc8d8f019a116c753481b858239c40128039006e3a9c6c78d6508ae076440d481d8b0606847258059072a168c02d85c31d4e033440e48138f263b040278ecd03623b3c40981971c95204e1ca805b00b2204c6c780cd0b8621de2c08ea69027168c0c58ea68f27013c02d8ecd058239c43c98025007600e401b8ea71c3a363c6b2845703b2204c0ec881b0f223b3a40dc3a1103d204e1c2881e8f27013c76682c11ce23e041c283b907663a9c7678ec70b021e4c3348e4b0ba620cc78287890f52363c066819710251eee32b89ae809f20646b28037009e3b0402f87bb1d9e0ee403847bb809e3b0402f88191aca00dc3dd8e4b00e21e4e1c287928f77013c76082c11ce21eec1d980b91d8d1eee02787bb1d81013e6df804f1d9a11ec40d8e4b034a3b3c0cb85a3072a38741bb858310ed206e02782c11ce216c440d847b06ee0e247534c01807601c240fc58d1f063bfc82a4819858202c473842c18582207a23ac05f08e91e4e1d9881889531f1c70e42c183663a1416084a91b1e06dc0d48ecf1c3a16947bc85831e6d0b0602884a91b1e1e4c7638c0103663a147538033035238742c6826702e61e1c76e81b71d9e169480f838b031236fc760820d058216f47684c01870a01442548d8f1d9a06dc76783950b4a3b0402f81b303523a1470e8f790f0e3b740c4820d135f1fdc768485b9d82017c3c84793836e3b3c1ce8ea689531e4c760805f09523b341db90408f27014c0ce8e4b0f2641040d9805b036e06a47428dbf1d9e38742c1885b10cb0e2c753485b852e057a3c9c4a91d9a3a9c1e08ecf077a3b1c029838508061e4a254c039095236fc02d80cd10b63b040298071070a06dc0ce81a91d9e392c70e85830b85216e257885a90c31e240b9485b80b606740388e4b036e0e1442d44a9895e00e40ce8e4b09523b0402f8071070a0ee442dc3b310323b3a254c19d036612bc07b836b095211ec7258e8505660a5c51a484387b210ea41dc7690f1920be769846b01e120b600d80f0903f0674725481d8316363a40cc06f1d8e3a9c76682df1ce201442c085a503663a140e8818b0ba20a5c6c788331b7e3c143c480cd0352204e70e845b806a41540b9845108b50b7e2d282de87ff012c7ee43f987f213841ff480f8b620164102840110311f364d787ce8edf168c41988311e0a3e1c7be84151f4515fe228826101dd015e02b8fd884171aa42bc407380e6069400187cd0afe0e143b7880f0416000a407c0530806168c7d18f871062203c33485d2901f1e4c6ea476f8f9a1dbc2ed8dd6901b074c2bc47dd88fa1b723e6c19d00e50f467c383d08f27168c2c090088edf01cc02e8f0c8ecb17e403cc07903a91d6e77c85ca8db31afc23645db8172)))) (q (q (ReplayFast.packedGroup 6 0xff45e182f305da086c45a82030c12245245acbc305e60b9c17684e30436080c393892290a70b9c17981fb1162214a457c123024a23ec47e802287b722bc1ef83db178d22be5e583e31881214e179812305da0494090821b11e2214c01188ff01562322429c121120202ac466475b824604943ad802305ce0bcc0fd8161181a2f5c0ec811f115e13bc27183fd010623ea3adc2e705e607ec4588c1b17ae0d646238c53005e16c402c8853181a07642c6875b1f05214e4298c61036235c2429cc1b06b2314c623802f05e6047c176838b0b02214c7988f8b0406086c45a808711e5214e3cd8852916313bc09184e3024a058c01183fd11622f5c4838c0d032e35c605d8bb4920f047c0ec8e169163138c27783fd06b235c40ed858711fa22c45e38bc9006a241c5e886610b460e2c3dc87c6920f138c27783fd03b623f44588bc707b6241c5e548b1823e076c45849078cea198c4834d7186b2047c6b881dd1c2f23f4458c083116135c65e38bc9178216140cb819917322f4401583a5009a19842d18d7091e3048c09288f311e2008a70ac1db1781384601d8e0f816a2e62362c511062e1b12706c0870259382e309861f0af118f620884f7010e04b431e8e048f870c7428b8deb0e4e1aa435847af8f5e1f0a704c5f709e104260b281630435041e08381090045381e1428de89c0b13dc67b46b18c3a18442bc456b8d621b0c2bc42d98ad6158436741e789f637ea0f1c1e705b2078a6fdc305010204b26fac43f07f137c674a8ce1071a3aaa6f7c671206537b628986b71bd70c743924d919b2213c26b9c5171ae5374e17d82291ba537a62cc81809bcf0cec6ecc6e7044714b4397421f84460bac10f4dd3838e07926e8c5ff0e4d373e3238dc29b9b14a46e1c33b0e6136fe18887269b3b14b47b140fd8e4a1c9c2ca80fd0c69363e374872e845b071c11681e49ae70c743934d658c8e1b4267bc3cf07d1302e35c87248c2b188430a857890b70c6c42d487789ce0fea3c0c7af0f01216e28588188ffb1dec3fe485182ee0a2240dc447094920663128726902b17047e847b784a61eda3e5c63d07cd1b6e097863d8ec21dda300c5c106c915fe15a84f08ae31d841f44275808209d2254c04b072e16c40358f8f06ed0ffe601826910c10b0601e80f3023e04e427842938b62062213bc63d05e909d606880ea8433011c03541a7867a14c439741938a521cba0c7c0271fba1b6c250416d88ba20520a0c5a51eed03f62b886ce818741542bf8172809f013c67b80b5016e39c476382770a7e030c1a3872e8187013c67b80af1aca05b405a8e71207604c401e8c69029e04f40618e8504ea03f4366814120bd03f60278cf702da02bc6b28131029e04f40618e85016e3b1c13b853f058202d47388679031e3a9c0158047028a08640358251036a1d4c0eb81eb1d9e1e2425440c3809e33dc13b8533034e3b340b680af1aca04c401e818f1d4e00ac0c98e4b008e01ac3a887550aa62d5c260845101da406c06180fd1b7d09de0d38ecd009e33dc05a8e71015e35940b6903b026200f40c78ea70056011c634806b0ea63c147ff8ed302b20d2c1a387cb05e9069e0278cf7015e35940b680b51ce240ec098803d016e3b1c0c78ea7005631a42a3815102b20cbc1a582f5019e1f2c07680eb1da6114413082770b12415422d8e1c831f013c67b8ea7074a3b3c1d18ecd073e3b1c1608675070a20620b6c04f19ee0a4c1ff816d1b1e013c67b81a71d0a009c60580af1aca216c3a98789009e33dc013818f1c3a099c40d418f9d4e1d4c3c48f05009e33dc01386010af6164c0c783a51d9d180601f87551e7a0cfc7cd818087ff05b46ce82491ce105b60278cf7052636747388d8f18160ffc0278cf7034e3a1401388771d9e216c3a9875103561e2476e8e1d1b86099c100816c87ff363c0278cf7004e011c1ff8ecf0c0235cc03546018326392c1ff8ecf0b4a363c0278cf7034e3a1401380470ea23f8476e8839203e36fc30087e51d81180616085bd00c618042e843ff90a23b1c6ce8e711b1e302c0278cf7034e3a14013885b0ea61d443c48edd07fe08046e1485b809e33dc023885a9b87064c725804f19ee011c0c481870b620a5c7608dbf07623022605c2c10cf236747384851809e02dc67b43ff84a206ac0eb8f831c39069e0278cf71b1e064c7258c0b1d9e16946ce8e711b9a3b341d683ff1fc220e46e1804f19ee363c0138c0b1d9e367473881931c96373476683ad07fe1d4c3c480470ea23b744288201058219e41a68251034e075c2544dcd98163b3c6ce8e71009e33dc01381931c96011c16080af016e3594763834d0a8e19e40ac8ea7087a16041d283d9011e3e2c12887c904023b744284dc9a0260d726e1cec71c16160c0d38e1c9b3b013c05a8cf69817013c67b81b518151a4e349825e9037206c0b9418f831e1eec70e418f8af616640c78ea69b3329cc2088a889b2b20042414193809e33dc0c98c0a9b2301ec161463d8bf207520c9c193033e3b3a0c9c2c10b7e013c67b8d9103260e141cc863d1d81064e0278cf7008e064c70e802900d536466c881931c39364616082170b7e160c6c88ec101ba01946ca4d9781a207fa6cac1031e1d36467f08839009e33dc1cc8fc698cf15c42b186ce8927124c24784f085830b04767804f19ee319c6b9c3a51d4d) (q (ReplayFast.packedGroup 6 0x1c42e249018712317247fc203183123f62f9903491f723ec05c804291f72f2c47cc0b100851f8617384e30bde1f840dd48f38b1e17cc33785b3116218ca478c6a90d35233617382ed069e138c2748549023e04840a948c98d521c9232dcba905ce0bb41a7865b06862cb245ccedf03111f8638387248b8b010c2e287e091630b9c27188c88083010470348998ce240e2429c2f305da3dfa41fc34312b51bf61c287f70f9a0eb41d283990df920a64148baf073a2eaa414c3a5075631023f0c0b117311f365d6838b17551ea61ec902a8dfb310c2ea8c3e8dbf3c6c0df45c5816a010a1eec4e905da1cba10cc123023e0104076415f850a03ca08ac5f31f39010e02182e7023e0bb4090834f029d010e08a80431852048c0908219021a042c14882a1054a303c61885c50dbe1f3c0af87cd009620cc5d28f0507b9171627684af09d2128c1ac8123024a1b7c011816117fa160c028815e8433045410c84af0246138c2768125184202745f0846f08ae226444a8022813b048c08f84e309da03b404e80ea843304540218c290176171460782190dbf0e8461042198b4a1f3c2e88025106620e47828fe107ba08645d245c583421b7c61185c518521f3c01284af09d213b45d283ad18421bf42538f0e8dfb065410c8bfd0ea63c143c48fff20aa05cc617845104c2165437e8fb28dbf2fb42578c2909d213b41b585a3072a015c25287d51e0a0f745d283c90fc10f7601c8c210f522f8208ac0431852309c08a8c21073a11cc6124115822a309c5e284ef09c61b7c2398c21184a0fdc1ee806f14a11b7e6138bc50dbe2e923e7c58118411f362d085d08dbf047c09080bd07b6309208ac11508e6309a08ac043185202ec179812305ce049408a802302c2058c2b3857503ea303c2d28c25178a13bc2718c2107ee0e743e6864f0c690456612804318522f141ac8c21184619943e78f051066168c1ce884c80872f14277812309c60494021811500460d646108c230dbe30941fb83dd070e25844148c27078202f45d24829895e309427484e30a9214e44ba46df978a04940918043022a008c610802f06b2308c2b9856d0176163c17982e70cf620fc6138389105207d45fe86350b1a0f647c587d10eb2214c36f8ba490a7047c1df88b9010223e2414c35918463084613802f10520efc0578ba490530e242f781990362303c5d28059105201aa41fc67b06b2308c61085730b1e0bcc17382ed09c60bc41dd883f0cc21bfc38587251862307c31981f50332214c60782af053224d208ac0430ada02ec2c782f305ce138c0b0857503ea045461388b10cf60eec31988c98cc21c92458c2e705e605840fa85750176163c27784e905da138c1fb86350cde1cc208acbc502c22ff401682e705e607d42ba80430ada02ec2c788b10bd618d41ec8f85070a05845fe83b11842308c2c681150f923e2a458c163181e05845fe82e705e607d42ba858f0246047c17684e305e222c433d86330bde1c9438386f90d6e1ae460f82af186203cc14c8be104ce2492458c16105ce0bcc0fa85750b1e22c47c2863491771adc39248b1984a12bc27484e30bd2152429c899a822b058c60780590b62048c0908edd1f0e015c1bb8bed08ee0454148837c8adb048c092856c90530e8c3a987511e0a3e1c8168367185e1be461840439842009405d858f05e60b9c4148c27116a19bc2f98043174a00ec01c81f517fa2f8431a858d08ae0f641b487d1042a06e43dd8c1e808722d42d980bb0b1e003c00885f30af219bc4148c27184200941d180431e56308c10c804d07461d4c3a88f051f0e40b42d68c2f0d1e30c2021c067184e30845e28c251f0a010c1d1802500822ff44d787d10eb20862414cbc508e620a2021c04302f218d241fc58f0cf60eec2f74829816630923edc66f0be620a42f742058e4a18da05dc0bb184202ec5e28c2b09de138c1f183fd040a047c04089bc840b138c27783fd01762f1461582e705e607ec102475b88e6317a05dc0bb01622f5a329c47318b117561d787f6851b16c43ed40bb8eb602ec05a82e705e607ec058828c88e7047c09083db8a8e0542146c02509de138c5cc803b00720ff45e388b117822ef42ea8bd1051a11cc1ed89f088e716cc5de8bc709c613b41df86751e562f243308bcd08de198c1c4845716f50a365de8bc1178e0b9c27182f109da2f6c14684730ca519862c887050bdd17562c286610f8e1e3c3c48f31106617542508bcb179a0ef43fb8bc90716168c2e7465388ba09bc58440bb85e60bb411080ba8be3012c42c40bb85ce0bcc0fd875b017617c445880b11782161c3298025023e04847c1878b1f2a081c3d8823c8be322c45ec84ef09c60ff4624820587c627c205dc75b007608145ec80bb176d081627184ef07fa1d6c17382f303f6010401d802502fa384410280bb175508160ee811f07c616142f88b0315362c1c41f82051e623e2c1b480df17be2e6c0cc83a517c91d6e3ad88b589d20bb439848b1916238545eb48b183b2077460648af840e080c60e475b85ce0bcc0fd84ef09c61d6c6158bc511620ff45fe81df115e0f8c61048b1978a30ac17382f303f613bc091811f09c604940b0802307fa30841f188fd010222ea429c38b071a30a40d88ba48eb71d6c17382f303f622c4091812510a6076c0ee8bc102c2008c0ee84e309de) (ReplayFast.packedGroup 6 0xefc6308c4702be30342c6838506f605041fa8c5901862ed41de8c5f188e057c606858d006a0e14091811f20aa20742288be7007203b2061c11f0242030c62f815107ea151c62c40c38186314c0268c4702be303401a8141070a01ac0a08067018612bc1e48c53188e057c606858d006a0e1417384e30ea61d447828f87205a41541b38c6508a231a42c8868f0df207f2061cc4702be303401a8141070a011c03581ab17ce057c6068141188e163401a8385023e1d4c7828789018506ae1fa8c5902820ec463083af18be311c1c28047031d057e0af803b176a00fc4d7415f988e05041c283f518b2057c63083bf07622ed4629802b009a06ac0cc806b1856306c3a88edd051907f639386c882bf05041fa8c5909c613b40af8bb5077a07f4236821907ea31640a0815f176a0ef462f8c470766314c2d1828483fb05041fa8c5902be2ed41d98c530b460ef462f8c4703fa0a160c58be683fb048c08f828501d5057e623858102c205041c283f518b2048c08f8125005607f46298359075e008c62f8045031e2f9c03587531e0a4154816845102be31920fec14100ce171c1b584a1079105060a08c4683a3162c137883a828307f40e8805d176a05044ad41d1828230ac0e880b51769074660d814118560f6c0fe83f518b20bcc27482ed09da017c02d84730436314c5fa8c5f094a080c23d8b3282830f6c0fe83f518b213a42768141176a017c02d847318a62fd462f84a51fd50506090811f124607f40a08c1b00ca314c01583f518b20f6c0228009023e049403587530ea21e247c3838118c619e40e88c5f0a8e11046fa809112ea07ac60641d183fa01845fa806518a6015c2d1819f18c1050601583db03fa01142508c5f0ca630e40e8806b17ea1d4c3a88fe100c63c1476e8f871072314c8168f97028231946348c610b6a1a3c37c87f28ca7048408f8fec83a30f6c32981fd008a30e414b81d103563182329c3db03fa30342c6802b008a0024091811f0942317c03587531e0a1e2482a881d02e611445f3826101e50f6e0fe800900320fd462c83db176a0e941c6802b074631846298c5f0b6e24940318c1b17ea194c606895b0cfe06d43308c3918ca0a5c1ff46538356256a1edc1fd00be314c1c4865283fb0fd462c893518c2311c0fe83a10eb507f61ed8bd703fa02bc5da41fd9172311c27184ef07b60ff45eb83f518b20bcc173811f09da11cc01c803b18be11bc5f381fd08ae2ab45bb8087163122e61ed8bd7015e01c45da465398be12861fa865287b724d463083f518b2047c0908c470b020f6c62987f718c622e40128037007a2ed45f383a515363e2c25083d918be025c4b08547088209340aa4a9b8b3e311c2c08d6e917324d463083db18a61fdc631859f06b2311c2c08123023e049404889250046075c60d8161181a014410680351171294676f8f8287b724d46308c470b02047c0928a5115362b241ec83db0122075c0f58c0d160700d4575cc070fa208547c143db95360fd462c8c47023e048401b803d176a2f9c026818f07b6317a564ca9b07ea3164623811f024a024c01b803d176a2f9c026818f1ada317a54dc38b188d294661580b50c7e2ed24b0c2f305ce047c0928093012e00fc0fb493587ea31644b08f2b126a314c5da8a51188e0e34015840b18c619d421d83d912b6311c0d581b5181a30e46038eff12e9294649a8bb5135f02bc5eb49758b1a047c0928f830f76075c6358be692c30fd462c8f2b18a624d45da8961033e06ac60d8c0d00520fd462c867f0876311c1ec838d1b92301a4b0c935176a256e05a8c2a926b0bcc173811f024a06c40db804303ee00dc0484925824604940b180650045248e7f68c3887eb103c27184ef07ea02cc5eb8fad006e02dc5da48b991723e0a48ac4ef023e138c1fa8096920f15f42e748ff984a316c42c8c1491f710142018c5491f3100c47f8a0a915f047c090814e91331c2439247db823e04840a845c58b1e005c00c82f109da16cc3ed42058b7e226207ec40b167102ee05d80fd0162383a07ec0bb0086016c02f82050b8a11cc07e80b11791171605880b9179508160588bbe81fb02ec102811f0242053c17682e708f60d3c021805b09d213b402f84a501f908160588bcc81fb0bb402182f300ba086c05d82e7141e08ac7cc89f68177010c17984e905da13b40908bc5015e02cc5d28c2500b6017402f847317da086c6118c27094a11ec04ec09d159202a4575409d814a283a021c8fb0b8a010c1de80bb00de13bc17982e7023e0bb427184ed0242053c0a884371e120d3c0d6809d05aa0b3c0fa846f01f9010e2e28c0111f208142e288fb00862f1c5e08473179a22bc5e380350b1a0f647c587d1042a3e0c11c807108e62f345e3811f09da048401c8bbd1e26054422b843516f522be1d0838917a23cac5e4420591f602ec17382f30b8a241c01d81f5040a37bc0218123023e0bb40908473029e05441a781b903420b2410e810b115e245450340fd81fa18da48ac5c5120213a427689150b82129c6cd42058176171447d804305e60b9c08f82ed024208143388923029e0d3c0d082d5043a22bc59a49238176163c2b0811f0242054448ac8fb1e46151c48042058176165417382f30b8a241c01d81f509c60812480c91512020e2c1d08c4c922b30fc6228395188524064808c4e920f))) (q (ReplayFast.packedGroup 6 0x5b40c7807083e71634581418f85e23eb40618125023e024430d81d707b617540fe80dd008a017c02e890110a61d44023416d81ba030c17881fd0372233206ec0dd031e017c1db828c81bb063c1ac80110186047c05d8ba501ba0e141d783b5175e2ecc5d586690b0207cc4928025007a00fc5cd8b9f02da2ee42ca836710663f142e78bb70b4217cc7ce868f17750d9e78287891efa0fd436441f397560ed45d98ba5075e2ebc1c282df174103760f980110186063c06e8bb308e620a206ec0bb06b2163c2db83dd124a17541ed80dd0bdd07ce008818f018607cc5d983dd08e62ebc5d2835905e6048c1768125124a2e8410d82031222008c2e28bb7080a2cc20f9c011017611cc5d78bab174a063c2e3866903e61604004838110663f142e78bb70b42211c24a8bba83e702ec1ac80c3124a16aa0c7c47306ce00440f9818f01761f345d58581175a168c5d28baf08d620cc4188f8707ae0e063c48f050b02047c012803d007e41545cd8b9f070205ca1ebc47f008a0f5a2d5c3db037d11fe201847e86cf07cc1b3828c88ff048c092896312ce008a1b3c473031e07cc1b3847f0172312a23fc1f3031e11cc1b382f10186047c092847f017602e4048809307b631040eb83d900061604581447f87160e44620436785da0174179821b0242308c612839108062cc40528ae4831f11cc0c78c4f00222ecc61481f305e60bb462b828d00ba086c47c428d8c7e010a0f9c18f051a0ef417881f3185202e462b42f1801200dc02141f385e2030c08f812506ce07ca178c1f3070a0bc4023445b987e31040638c1285e3047c092809307b202440eb86df0b022c0c2ed404797fa308401a8046851b063c0088bad17660f1c2d1801101762e941c2821d843a2eaa0b6c16d04de116a10ec58101860fcc08f81fd012e00fc0eb8b9f0d921e24419847e83e701b4021418f843a17ac008821d07822eac5d68ba507760e14061858f051a2e8432985f30b66063c0d78b9f006a07cc3c387c90d921ea460341f38b62016476e8fa90311063e2d980c30be600441e08bab07762ebc05d8385023e04940f9818f05e107ce05d858f037605840f9803f030218cc2d5856a851b0a3410e45ab97522e9417382ed069e19ac1a1895485e32ea45cf80350b1a13bc09182e709d20bc427682891772300c3c78f3120aa05b422882c117350a360d183c100220eec5d785ed17522e9417382ed069e19ac1a18b72843b030c2c784e905da19fc10e85b90bde1bfc397421d8cfe030c2c7821d0b660a3447985ef008607cc385863f0375087605d85ab0012047c092821d03ae024210ec0c30b56002410e804503fa1d46061811f024a02440f985db0dbe1b243c38edd017223fa36fc0b918811b2601a858d1f0516ae00880c3043a010c36480370b56194a364c0c3008619fc2c78011035615b4458863107e61b7a10ec2f305da08746078c23185a102c1068a0a8cff030c337867b002219fc02186df0baa00dc36446df8dbe308c6128c2d181e308402c83870b511b7e021863f0ca51b265d282e705da2eb45d78bb7175610041c381a317520d3c1a18b608cff030c00485d50175194e5d68baf176e2eac5d08387101d175608f81250122189c04944a18b6e410a1edc11f024a0d9a008c0b500210dee00c8fa6851b005c00c858f0be619bc2d985790bde13a41768f6a808f030c08f8125012602441ec81d703e62ff42c68aea80231284061801107e602ea008c37b001202d46108011071a0e7c1d18c2307b622d2008c009008600f405a8be1007e2ff46108025008e004461185d50346307c3c9828d184e01243508bec8bab02d40088c23008e019c0618219094302dc61240118012010c01e80b517c200fc5fe8c21004a030c023858f009a0a3460f81a30022303c2d48c2c851b11047f1878e802317cc33785b3094217cc007801105ce138c14645ab8012010c1dd867b07e610ea2b9c00f0022163c17384e30be619bc14684a18c62023431944418b1a1eea1fac3d903ae025a1eec0090f2108662db8009008600fc2c7812309d213b4090867b07623d1c2f781bb0e020b34385810b094d037638581ba808f019c05d8047070a08641cc83a5105230fc06e8009007e1b7a023c047043302d4614418f83e600fc0484047808e02d4610411785e60bb410d8218808f011c05b80bb00ce02d461280dd007e06fa06ec1fd0185011e05b811706b202ec492803f008e019c179811f05da048411080dd038a0b240a7404786b2249401e806507ba011c05a8c24808f175402380b5031e309a1eec0b517c10f6e61285d5184d0e0606f89ba86f73eb405d4117817602d408b436783e6024208bcc23009a0d9c061811f024a045c04981fd01220f6461281d703e630847be8bfd0fa208543e341178b462e5c03f8117023e00fc3e78c2117fa0dec04b81d70f8e1e1c3c78f871e623e8c1bb8f8b079e148420a8d6a86f730843e785a301860f641f98f8b184a1f243b78f87109a107c7d1436780563082146c0f507b90a162d58ff2843317cc2de86710c9907f61f98fac81fb13a417982ed044a13b42528bf317d62fc45fb8bf908f2083407e41ab824604942b985750045057e27480f709da12b417682f3043630946118c0f185a30c447d820d09022ce20a0c5bb0c99030e0a083f518b2030c5da83b318a6) (q (ReplayFast.packedGroup 6 0x95c40e811111f60dea54fc82b04862a6e54d8a9f02ae20ac2cfc59f16e12a6e1698a9a953f0b3c54d459f843a167a54dca9f15363d72556c5950c652a7e54d863d10552a6e415830b1e4126be18b8c0a92eb167c5b849678a1e3cea49ac935153e020c58f49639de6256a059c0b3015e02dc69c495b8a2e047c6b988b10be6026a4aac5151eb6185c458493581023eea426c84d00e1249622684f0924717b40384915866e363a415c82b142124461b386b91515241e0de81c500ba3c62480c34f065e054247fc76f03c923ee0bf85e3038123e612788cc91e717a434448478ef6211a466c331069d184e321861291731ddc3d181e28b6b16cc2da48b5888a0866291821883ef072c11f81f69163069c04d85310b761f7a43bc32d04820d3a431c6b906ce054242ec3090331214e2968dc290a30e2c66a484d80b6057a423c8630e3d20fe661871d197d20ee0548ab8816731cc0598cb88b6b16d4399482b815229c2414c6770135207e12a86e9055d207602d8110851700e4145467f867619fa37ac6e9034d039e28980e68b3f167c5c946a590961a92307c531067a1bd2205c1c70815183618b87ce8a9b183c2a6860c8c27184c432467f8c96192433f480f8dd23f34392480d8d720d9a3f9c62703f105b604d864302d91f9620a8b888e971d2c24c47e18c4a35ca3efcee901e91f3e3118f5a8f9b0bf40cc47c78d7a1c4a275c4df09d60ff23ddc4dd10ed1ea60e782f48f4b17a4125817703791e76040845b0f23374c3b7c7a30eed1d9e21986270d011d6e08881448ea304dc0478d908943140430484a08e1717cc0fb46fd8ac23efa37ac7df00c20512154c03d0551096612c869a8dbf09643568f568d27095c011467f86263b8c77982590af119a63b9845a8cbb191c34344ed8de613b232dc3d307aa075232bc4e309de24541fd46539de6203417a463d843a055a317c25905e909ce18982728bb7176c59d80a71595176e05280a915d9175676c83448b8b006c08845b98d2a15e22d5c3cb0786017c78745a9834e050404d427383ee09cc17a459f8e6e2e422b9c531067a1cca073c0e7027515b6325857889db1bbc2bc44a1810a126620a8cf6890f1824205447f8632023c0fd447381f611ae291813e88b714146fd440b810a0792202c79d0f490fd62d2890687bb0c1431e42078a36081a06ec58b01b90f6e2088e0487af0c4c42842bd8066207208ec0510579032e08e80ca87a30c141784205862e08120fec30903f90e0601a8c06852701641494359874640b213cc3590de9033e13c80ce86cf145c6f542f18a06383216fc5031dda3832089c52902250b0628484350a910a3617d82350689088627f8dfa8333140c0cc421d8c8e026a10ccf61027d081e2588ee4840b1ae439141fd8a0a04b20f9c62f1eb506ae29981568333020c096418f8676191c39641898dca412a0b6c33d0a62026c39786452095057e19e8d1a822b165408a4117805616043f241098e2e1c6441540fd8052160c3f240cf819e1a4a06ec26f02e5031e127814e808f121c0c4401181860bcc176801101ba011c5d28bb101fa2ebc08480c7175a16dc5d5839b022e2e8410d820302da057c598416d880a410c5db415f8022011c0638bad0212030c17682f3022e086c5d280fd175e12845db85eb0cba29ca08bc0dd0022011c5d880fd175e042405d80c7175a2eac1cd8359124a066401e8b9f17361e4c0d18ba8818f0424023801101fa2ebc06e8bb1174a02ec201838f018e2e840cc8b9f17562ec45d7838f06d613a4276858d006a0f140d18ba90f262e6c6bb8b9d094a2de2084c047002203f45d780dd17622e945d98669074e04245d6840300a6168c7d183d11755042606e8011008e2ec407e8baf17660e9c5d28359021224945d082df175504265d88baf17660e9c5d2800917560f2c16f8f1b174103f606e8011008e2ec405d80c305e6047c17683f301fa045c10d822102122ecc0af8bad06b22494012803d007e2eac37e8b9b173e025c22b81d7103d057e008804702122ecc06e8bb1174a02ec1ca85a30439042606182f305da045c11086710be6042410d80fd0022011c05d83f301ba2ec45d284ef02460b9c27484ed024a163c0cc8f2b0ece18c45cf8bab175a075c01a8389103e114422a845717722e6c0d1803d05822ea41a780230d7220fa08bc011008e02ec061811702be19ec2dc816d0ae607f20b6c1a3174a2edc103865a82bf045c008804701ba2ec45d280bb1766057c5db82070cae167c0b68bad06b2249401e8bab17360e8442e416d86d60e5420583c91661057e08b82050185045e07e8011008e03745d88ba501862e841018051022e2eb4149879b0ec6057c5d983950b5216b45db8bbb0ce240ba0afc011008e030c06e8bb101fa2e840288117175a19ec5d583890b522edc2d99038822f2e8405d83f3174a045c5d58bb702da2ecc1d8815e82db16041d0849882bf0d6409181250b1e16dc33d82190356008c31881610fc103f605d80c3001207f2023c15f00860bc406183db01fa0e147d68047024a047c04881d707b207f436f81f30bb5057e03680fd81760bc406e80c3023e13a4276812503fa02441ed81d702da15b4022805f00ba016c2528073031e24042d985b50ea2057c07e418f824a047c04881d71f5a0f6406183db008e07cc22d416d85e2) (ReplayFast.packedGroup 6 0x343c7c0800d0b8520de02d85419a1e151c69d900b00ad0fd64018d3706bb0e2c69a4117886a025c33a86710cf210dc3278117016a34f46938d3f06ba0e9469a435d978a14cc1fa883716ae0d7469b85bd0fee3f4400984770586150425f8d3a86bb012c1fa88311f0e15f402380a906b915062a084928fd31fa43bd83d0822f10d404b8679086e3ff408b80b51a6d045e21a86790cea025c5da80b5022e34d25dac0b51a792eb62a38d5884fb151c69d4041886a025c33a86710cf210dc63f85470a8a010213ac5a50b9a20c476e811c808331f463d8bad038631c40df85a518ea062c636827d01de010413a4bad9ffa31dc2d18395201a20c47c3805718de014c2d68c81043a40922dfc5b30b7e06fa2e8c5a50ba1011e2d2804697530c5c2858c0a97430cc439741758b1a05d224fc49f10290df67ba837c973f16c47d0454f806a1154134854f18052e7638e8ca48a1f143c236417582ea0da236ac4550da9167e00a859e973700d46018b999dfe0da25cbc43b0a91212e751871d1d411906675871d19d9153e425854e8b4f169c3204b938c460a7a41dc29f034e185c41d4b9186221f3a5c4c33b0e592e062db8fd090cb185c43247a585a61e9258cc31b1631037601880dc85e70bcc00885ff05ce07ea5bfc0290005170e02c85c285bf0c1416f4497892e2dea05ccccd073a33a2059c0b3016a02c405c8c7896f7018c14a4b79802600240484b77967239925b0cb59199a2d8467447298036003404a43158a2e1ca2073c31501cd2dc61d28e9296d70bf40964b5996b23a7c1c68eb296c30e2c66b4b5987320e947444b5394fe12c45434aaf89f613dc27a8aae95eb2bd42588af68a6f058429b4b4f8286117a55dc4f909f613d455d453782c606ea12ac2550a6d2cee54284b114f92cd659a8b6e8d270c5408f8ef30d260bd259cc0b50172337a59ac4b116d52cce117823513cd1aae28d84828b8b004c2e246a38d561a8a4aac33d12a90a7e288829e85e3021c30382f08bb704842ed81449663165431a495b8a221abc39247df823e145c3ef40db81b62a2a164c58f1ded09de16482cf04bd06062cb818081b7256c13b80db02ae2c7e1878ab28bb7034c17a427784ee256c0ab42778486256c2ed425b8036096c13b4963867a047c18e896292b7036c0a38b1f01b6051c19e811f1de6256c7ae4b29867a1bd46ec8110854f0a9416b40d3854e034a58fc31d1eb91ebe19087ae8b733ba42dc84f0963318ac35a872292ab04844aa40d381a622ee34b825e8dbf094c19486de8dd714bc7fd410d8dd60432195c311065622ea584c25302f12c1e18882708f5b03dc3d64b03889613c2576c69d0e192bae313847e95cb15842cb8906905b002c41648c9863623222eac2bb0ba92b2e16682ae959305ec0fc47af85761eba55ec50f07f905e618081790fc922c619e81211de61c9c30c88b08f6f0c9c3db4ab9861a09245458ab3866229e2553c699089a097a491c92303752a8e00d800d0125036e06d815095131dcc3f241f3863607ca06dc0db02b124460b08163037922ee165834e84e3144445d417981be09c2046c179011a07e206dc0db04920c341978911069d036e06d89f8851b0aec146483b858a06223c0c01d001e0242162c515107508b621985eb0d11036e0ac89c502a208b410e8a890f0208b455180970102090c16240cb81b6032a544c23915112a8e1888121065a25567798954953f0c4454dc32d048629e616a834e926b0c44392483b8c521f4e35a8720841714547ad87250c2e18a4105422d845a05423cfc32b05920d3a14fc6b70e4108b60ac89f90f020c44090832f1de6255404b8935042208b414f8b2901522d4a14fc9c5062223e414f82d516850a7e188809b034e16ec090832f1de614c432187df0422144447c822b038e0d3454f80df14f108b650882110f020c44090832f1de6255449a87d310760ae417f81a70da62a8c55e8a9b059208b4553879f04a60c9c3a487ab053d2a8e0e3822b04220c4449a87d305fe2aca3e9caa316b22ca43e98b4f060a0bc6116876f05e120ee50887811076071c17f832f06220d3c11381211de6255449a8ab39512299430388ff05e12a7e182812919fe1ddc07787a30a2237440f24a9b8bfe181c7ad8ab28fa717fc3038f5b169d1e060a8878102b10a36190828c8f031e0454647ab81ee057a13ac27508d91e0641589f90d4e090c488821d138a02043d58a890c0a08e43c081fc8f57084454480810c0a08e40fe87ab04de1f4a3c0c2690f01244616a8a8a91f70974224c6ab089122e62c981f88fa734cc3e98d788f5f1ebc3d648478d761aac1bd47af8f5e0d1240fc6bb0e251f9618084ff01be04aa3edc03901d511ce19484728f57020445c845a8f03020422d871d11711b7e07d8523053e1e0409f46a78422288a123c2471e4109c63d582708d471aec2bc41fd8a0a0c2442381fc8adb007400780928a9f1a9c2a786a286f719242b6421186f62444108437b82b20b3c1bd459f801203b21bdc82b065a084418b8f00858b10f469c8b7f0fca2e0210bc32d1e0103a60748f1284232a7c108882b042e1bd42cf421182ae20ac54d821702a22a2c08f82c506160ccc12a8211103d085e54f81571056167c54f8159062a055c3ed8a9b10560b4c19c86df1bb2069c04d86e5042e084c324815f05ea))))) (q (q (q (ReplayFast.packedGroup 6 0x58c0b0831d06ce04ec04a8709080d0b1e16382db1b0e0e7c6bf42db871a0e4c6c042c7991632241c38c8c8513042c0c5c4cd1129042e0858149025e21ba04ac00f003a216c3e780948217042c097c0a7111d042e435801f001e03ac43e812f10de052c0858ac110fd05e62188548825f062c180850b058e0a244378895111614ac27e80df01061524682812f1a02052c3b9845506be220c3e08179110e0b6c21b83450476227a254c4370a910b1e0c5850b0ade003c00b81f310de14ac2a4843100e23c8c144890902c60584443889501be33ec67e8d0518da340c16384b309510a2635b84708317003c00e809103e615b2086c6b7099a11c2085c87d0576220a076c00f003e047c07680eb051221f400f801702420434085816302c22ed46088bff17de2f8c14e826f187a30ec37c86fb186e30d42d2818b18652ed60b18161176a099c5f4829717f52ed65ef829717b90a2643f810d85da04840b18017003e059c08640ed801e007c0b3816105120a1c35f80ec90c3047c18e8ef2855f099c4308f78855b14a46e7410d855a04341574605913e1814454490990d6020443a48c5918a02044844bad92ae17f639c89aa89c31b9437086b1053d0bae30882eb0e621374273872705ca17f2175c2e105d61c9c27085fc973f13b47a74b598de22942584c2bb16112cc6216841d14e52ca62998b291b32299a594c41b084a297a432c28f1991074e0e98864962f03d439742198da6086258ac6f10dda15e240ec81d001a3e02586c52917412946296872a8ba3145c6b9836716022cc227fc5290a161cbc07a873088c713fc06f8462809700a40258a51102d138e39284dd09c61cbc7798188820b16040258041020a1742580c31b11922c6439386190af103d62dd87270be603d2560c6e902250a062f985bd0af107c6138829f05c60b847ab872d0c8a1ac201fc03f03e20a046f4425584aa1bda41dc5f500f60ad200cc01910751a4e00c869292b700644ad46a380321a8a105c01904150dee00c837a908f0064423467f803219fa329c0190ca505b600c816c89db006427641898032062208ac0190229185600c8614820f006408347c380321f0a358c0190d612ace00c8e0a8ad700642b54a9980323e72357c0190d5d1ef600c87bc81eb006407a4579803215e2011c019004529e629686e70e550d86026839706c1229e22384c308d90fde1fb8636912700347ed48738a521caa42ac3370e612146127879e906f0c4453c483386621cb2413c3910756332240ccfd30e5d1ff628e853a860b147c29d42f1860a0bc200cc019114d0d7630383dc804309041ae40198042006433087fc8b970c2c2e547fd9126029c43947cb86521ee607d88b48f370e6466546ff8dfe069a36dc761104d1b2619e8dd88cf31d3c413853a8ce31df423946618a620cf459481448c6b17ac03845cb85a20d3a2e1c6231ae516b618d86250e45150618d881888c71f943fe84628a7f18946df44a586623762204c31d0275101e33081c087eb142c64f405780ae397a1c0c52709490d761968f8c8407161c101434383b61b221a0cedf1ef10af65ac8397075a0e8c745428f87120e546674175806a05d213ec3a119b107be1f981ef012909d61278a78832f14fc2784191874a21420b7c30d04922aca08bc0830f95043e3b083e4821314a416040c988ba0da2050c5bb0ce640e202bce6f090236aa029c5610ad218d2023cf030a7501061d28190804b1c742a64007881e10dc21a86790ce219d404b81170082357469e8bd3179e31f44018d5306a6014c0238d1f02b6161c0ed8057162a2a6458b83cf0a06102405380a901422b04580853f02960ce45868145068206647c0816f0ee2009401c8787099e001c0648d0680af025c02b8d4c808f34f421b8d4d008e015e1c48bac808f065c697803b0b6204743cd87630a8e3e045cf8d5908f63442020c117086a025c33884370c9e09f4084804118fe15f40238c77072a151c63d40479ffa09d46384041822e10d404b8671021231fc2be827d086e193c0208c771ffa011c6384041822e10d404b8671021231fc2be827d0c9e168c023805318e201042a38c7b0b9620c47c3837700ae16b423b8c6f19020aac08740418212045c020420383b63e0a084c109086e200c21a8097022e09f4338835d040508f600982b4840710d404b8437081e193c1018583008e160c6988d2b03b6168c3dc816e8407193c1018d31008e16046a742038c9e15f41018d2b008f014402342038b4615f421b864f00a6011c689803b2016151c7c08d2d00ae3432023c203008d042621b8803086a025c08b827d0ce2193c0cb835d047a168c0848d2100a615f42a38d1d0b96345c41988311e0a3e1c1bb847700ae16b415e8d0b1a4a0a3c67d41098b460d4c04b840f02b6160c2e7883310623c143c48f87021205bc0ed8bd500a621541bb84070812353c01a90551ace0e020b7cb1515322c5c0b78f830d920f3c281830100621b6c1f3423d832e355468c81db0ba62c5c41a80a903423e546a2834304790d761ae8395074235221aec35d0716151c6a5435d8a8e354213ec679086e31cc4018d3706ba19e421b88031a6e193c3388d3f0afa0fd469380530a8209f42d1864f0b9620c47c385ad1a86191c81245418b4615021fac3f504fa200c69b85a5106e172c4188f8700ae) (q (ReplayFast.packedGroup 6 0x14964c3835306aa149405589210676370c6ec863b1332103478f8472884313cc210841312c915e619d82da89e713cc30a86050af2103c08b857908622232319c73711dd18c621481168c2b052443645798af218543188605111a045c20a88908c63142464f46158a521524286886c8c0b22140a584f390e213cc302812f014e251a302c4f30af20fd42078431014e02944b68917022e0cec45e831d05b5045e1a883550f9a140c08b45d98f9e0c740a743e78bb20f9a09fc11b06ae0d5426d8785027d05e6284817889e713cc44d88a51bb20cec2eac87b01562242279c579114a22ac2ea84f30a0222342188c9e8bab1c54291811b06ae0d5426d878508e62b0444045d186ae0d4c2dcc0fb090a201c3c284728af313444524577862e1ae440745758aea02a40528aee8aeb2cf40538acc80970a74025456f86aa0d5c25e456d8c2e02fa2b5ca2705762932202cafb014e2e32183c22b038e1284202830689ff0cc4188851509fd14de13785368acf1a343ee45378d4a05ca0f8c5950bea02fa007c00f03e113fe007863289db003c3ad44e9801e1e02254c00f0f2511660078b9e8503003c14043d7801e2c5207ac00f01e90dee0078b008697003c2e842db801e13fa00cc00f00310b1e00785b88553003c4ad4295801e1f7a144c00f0d45082e007820a850f003c1bd4225801e211a0b6c00f02d9082600784ec8313003c0c441d9801e1852083c00f020d059e00787c282cb003c3584163801e2aca0b0c00f0ad504d600786ae825f003c3de40bf801e15e2011c00f0045015602a90288133258c0ab409588b2007e01886e2801f003c0ec85750ace058c0b2801f02ce058445180990c6a025430283d70f4a3b5c1438eeb0d7e0aa431840998132003c0ec815910d6055a04cc8a3001e0262021c3170d9d007617c8134802f021c3c883d0801f04bc007816502c6191c19d8224801f010c00780bf0086005c1a58295130a029c4764017802e003c39a812f0486254200bc739001f04bc06d8243025e0cec021800f02ca005c00e82c7012a1a4c2b6412f825e0924104804311060a2445440bf85b61ce405f42db92ba1cec4d342c7858e255a104c24b025f04bc1a585d509d23d8c2ba856f049e1932097c043115221e41288043025e082416d88e90aee02a44a244078a0e12a216dc56f02c6003c00b81610bd2025416981c100e210dc26887110dce16aa104c209080e0b6c39c853711a90b6e00b801f11c60cf429882da8aef05242bb486b86320a52430c4470986129a104cbad041225320fbc17b03ed055628981548077070c01d81bc8dc703140e842b18dc60974158481f8bc6207a41dc501079e136a35bc51109c10c5618e831489c316442c787208953132c2544111801a002408841f189c21adc0f840c980660322147c397051d06461ce8190880f1ba420343038a0e0c0a164c66f0591200e186887687df0fbc41d43b38766200a3a8c11f0ea1096e091825a8f5f0be43d744878b1e2b92183c307090d1ff618d88b08f2714b458a872e8f0314b43adc311066218ca365c25d0d3518ce58b8f628bab05940b3833105e90d1e19d82f4826b0c942ea847281db0aec16f404380860c6c14a86cb01da0cc40ab40ed80860c6c14a86cb0eb5010e365800f003a03b4048813510c2010c14a815680870d1c02140ed8d9603b40ac89630d96055c076c6cb01da18cc1a3875b90c205420ccc30103311b2e451863597520252319c16502c20c440fa804281db0484076412b85fa140c095428782ce058418982868c0b0b4c04a45fd8a0e229a2bbc8a3067e15b60a78537802e007c3304409888a118a203c16302ce0cdc565434984520d1214ac12105290c0e29384c30a910b3638181a683b30764451804305a602540ab82cd0a620cf400b801f05b71b243ad42c793561cdc4d04295867a3bca104c5fd1335077620e87fc83b30a5445141278a2e102205fc73512a1026616a829480870cc40078165002e059c00e80bf0622218417a8011008617fc7ad8098817f02fc0b2801702ce0d240ec40bf90ea02fc09341d985ea047c3c08042817f0c3c18580bf0f02076448885e90c0907662b3857702c21b2c0ec871d135507660ec81df03ba378a0eccd2303b63502093c16502ce049c17a418b873a082205fc0111de60c0c05f8349122102fe0c582c7061e0c2c0b082db017e000c0ec887485b706e4007801d012215d42b38017003e058403880eb070a17ac1e086331a9e34846a38d5b0f2634220c5c00f002e0d240c58910858f0b1c16d8303869214da16dc3490aea159c319800f002e18d448842c7861e003c00e80911a7e0d2414a88c483170efc0384127801e005c00e811f0122010a076c32f06223bca04ac2db10fa0254076833f024e053c16387370316227a163c22f047621e410e889e812b025445440ed81da0b5444140ed852a0b1c1a5834701da3bca163c09511520b1c1138294858f0b1c1448882858f220c16382db825e21bc0a4886a858f21f40c5c5291582373c0c58321064624320c5c3030a522b040c587730f820d1415d887e831721743f2888b03160b0214ac163001e005c0b0892312210a2639b889e8217141c2668548812b042c268800f002e01c4144856f09920a54266801f01e2151c43e8887058e037c43584d1001e005c038850b0ade) (ReplayFast.packedGroup 6 0x14164c48143125d0b9630882e5097a144c49786110a0a16e40d3818f0c27234448580ab125516e6002811b09f60d441ab83530da61b8437286ab02ca20042dc87208a0b046c28d800506ae0d4c26e8515122a24a449383d10ba21dc428288d08c2326bc10283170d72137c26e861d0c22138c0c482e90d361cac32281648a2712f400289890a2624b43b889af07a214544b744bd897a046a172c89b000a0bf408d84bd0236146c00284fb0286144c3b88821025a0f4429d807f12de103c3e782c50c460b8417287bb0c2618d60c4872e8a27046c1ab83530ffe1aac36981a7031e144a0a1c11b000a1f9406f87750ff2050a319c11b0e7618cc00788a08c67046c39c88aa8a0b14140d346159bb21b24170833b060a09c4289c63511bd0c1618289a889fb014c81c44658c860baa08bc00506a20d5c06f8464800b045c002889c820f14bc0838144891b03ec2398f5f09190016002886c897b185444b4005800a144c25e84fd0c651a4e4be84b112f50d2e18e8a790416059c2f9834a8cf30f5c2548a51067616f432644fd822e19e427e89630c62055a33cc51709d2045c04c4633932212c431989ac897b144c25e463393320a64182873b135118c644b84a50c2b12c444d45138a2619e22aec33d1bb225f2289c0a7112113fe055890e89fb265c258898e88c312d446c896902da25aa211c8e10962237a140c94b096225220a1c35106ae13d42304005800a050c08b899c82871a4c0028143084626b428b831d09d214b44ac84fd131e13d44b188eb0a3e1cec4d1861512f235cc308861d07ae1cac4c1863b050113f6349851309d218cc27ccd7306ce184409a84f38c8a2d62211c423000a265a0a1c4f3028625640a388ea82871ce408dc117113900163498423022e00140a182990236264c252894e82371c5427c84fd02361cd44ca411b86ae0d544be851d083a02a429d891b10420874267811b11c113f629686e7094a1cd44a98dcf034e251c48780ab11ad0a664cc84a512bd050e0a18999060a0a644d443058dce14b46e781a7130e248405588ee8533045c39d899e8503104431841438e72045c4c986c911ca029c4bf410f86a60d5428e840c800b0c740878117028600144c989710f9e0a020a1c31d04e2043c08b855d0d4a050c27a84fd132613fc4a74143863a09c42ae83670d3a045c1a8835708be1fd43f5814314f21294182863b129e1474348414386ce1a741ab8351063a09c42ae845f0286208c4b18117132610b414c46a5821e00144ca85c312e1001618e83671ae6145c002455d92de26244a484ff8a5a13fa182c4a5128d0a6618288e0821f0c7428b811706a20d5c1aa83d90d4a35cc1b382710bfe1a7427e800513262624087899485031cec4ca410f88be109408787fa800b1aa42ca855d06a200142ac83530dce29e414081151d223a2471686d71132215c739818d0532205a352c3d9022e0d441ab83551ae637b41b381670bfe13f434e86af08be1fec3b083e50d4a1a8c4c946af8d462622352c41112fa1a8e3228a788d27108c08b88c1117e22f434988b70e76230c463852d1b9e1b9c45981a7015622b2349c423117e1294463469186a60d5420d840c89fb045c348898b09fa25ca348c4f509ee25ba319c9590e76268a2dcc69d169d108e4368117113a108c27a889709f212f6455831d0b71108e08b889d0a360d5c1a9835508461b4c35588010c6622ac38a84bd023619e64388739028e2212319c31d022e22741a9835708461b4c355880102860d441b3869d08be225c2dcc2711149108e21188ab022e227428d835706a6258c4388633066e16e44404633863a045c44e872d0c7622443188117113a106c20888a10f9e2232318c35306aa19e42064423822e227439a88a1031e108a30ac7cf1345175608b815689db144427645b58a6213fa291c41b128d14163ff86d30d55045e08b8885029a052c282887088430d5c1a984208a0b04bc45585b511361c5408d852906ae0d54291886d0a0a136c3c284731102245445245b58b6a045c44243e786a20d5c1aa811901060f9a2dac14b094a23ac279c0a713050d360e0834d037d120e2da85ee827f149c4304117822e04fc2958dcf08472244054887a822f228408b813f9122029c438411789e604fc08b835706a60d54446888911222294364889b0136069c290863b0da610343f7874d0906185439b8019115504fe215841f12c9045e27983d9027e108c08b843b0a1a327a211c4230a52373c2ea88708c2b225c259889a8a4b18c446c44c991de029c4c3442389e605242118888822f045c436413f827e045e2798117111104fe09f886c8847045c43644218ade365208bc423022d04fe29284c9084204fc27984d311560d9c0b386fb0c8a21ca09fc5290a021c5429284c909e6134c48a814910e20c9444d88810a4603ec09f44c989922292302c50d023e149c1b38d730b2a18441eb88730c8a05940b0869107de0ad44168126884310844504525899a2292210c60508421cdc30a89ad0a52245429289408c2b18546b985ff06ce1a7418e84210a1a181432783d909e60d441ab83550a5215e43198ded0c6a13f41f287e30ff2117c2578b968c6b2464055897a8c670c742bc89830156247a318c9130156259230ac605027a1ec2302c6310c2a18cc31888ad063a23742bc80a9119d))) (q (ReplayFast.packedGroup 6 0x7965a882bb16b906663e08773033208841aa8b8483330d4c561401982860f7c0768411150a069c04d85bb0a161ff42958121058a00641f386e1031240e41e98e0903fe3ed477e40ed950a2a0c53183df0286066420884170a160dec5608ba902d208ec0f289c3144228d407689f683cb08ec16e8321154a2c2c3e6876f03c9105e531809d0a161ff44e18a0f05e227da208c14307be0c742bc83df029202720ccc19915c2029c5b3419996da2d8c1ef814302922aa45b38b6f0a06020c2858ba9169206643bb8761093217fc303872706362c3a175c64705d6373c26e818f0dca1b840b581650fa5103e58c818882d706245c4408b8116008a0b4c2fd05f22a82002c16902d600121f3c09b034e0b141f240cf86f60cec18e811f101a0f9c1b38d730d521ad402982870ca61b44067825f07ef1ca409343e7863a0d9c162820b0d520f9a1bdcb1906f623241f3c2870dca2e221f2c6e1050d0796042860703c9035634a80d503fd0f7e0ab815905cf258c0a1412d860204b2002c2e700090d5e1ab808501062a721abcb1d01022ac2165c73501b5050e543810f05961cdc54182ad02850d560538af286a7029c5914351952a029c55b432b839608fc23f4117864a045a184c209034d0016002855e860b001481e42e7800a12aa172c0050e890b2e0878a4705330a640538a6e856702944ee429982962772126c24d11990a26284843109a2327a140c3c30b8216aa08ac08f0fe5043e5408115150e050c10e810e84bb147453742558c5e09520a1ca0f015229ba08dc3bd1099045608a8156822f0c8456d4115950204540878a86822b05441278b1f1509043e39a8a8280ff1b9443940478a5a111c28887210e4e1b0417082e709523824398400f8bbe1a22002c8a505ca00142528dd907be043a002c2e5001e046c39a8005022e0c22002c2e5001e046c39a8281022e00142648b070846029c34940058502046c00284250836261c583896d12f614540a189af12550016140811700fe001408d84fb06ae0d4c023853b0da620844198ba10fd61ffc31d84e509ba1a4424283e7130e03dc49c825d1b7e24d4165811505650a062ea811780fe001408d84fb06a20d540d386d3022e252c4af8289008e0a04288829f00321ff42ff894311ee1fa41f242898a46046a08bc1a70da601fc44d81171155011e002811b09f60d5c1a980470d55045e002811b09f60d5c1a98b070c621aac3a68825085a14ea03fc07f0235043e25286c911ad003e172811b001e01fe28d851f0a3a157446b84a511c1003e450807f05ca0c14195810f0e2a0b9423b84a50532003c08b8948821f0b9403f88a1060a0cac38a873d10ce210408d83e70612043c46b88ef160e184421188df02862342087c11b0ab6174423982890a721e0c055874f0b4e043a1f3c11b128e25f446e89870ba22c1c349432b800a046c27d811906ae0d5426784db10421e141f3832b0bba179c002811b09f60c24239846111ba236420b853a87cf12946ec88d707bf251c19d84fe8657001408c811b09f615bc3f6835506ae136c3c284cf10421dc4184847311ba10741f381e70a76043c46d88cb096a18ec3b388d886132384053897c860b001408d84fb02320d4c1aa81a7013605b431d85e305620c142b787ed0612157420e840c8613001408c811b09f615bc3f6809b0c76069c36984210a72043c44843058ab215441a987150e7a21a441a85cd18a10ac67aa815e8513046c28d835706a6123203fc2e5000a046c27d811906ae0d5418287150e360c2419586e9122a1bd43688fcd09ce146431d84cf0ade1dc43f6812d00fe0ac4144895311ce2604055810f08222474207897710060fdc3dd4289922a146427384e50dd23f343688103066e1914321828885630b2c4424289800a046c27d830906aa0d5c38a8119099e1dc4096856f1002217c41087f5051212f434e871f07be02fc35682b113121f9449743df8bfe1a7403f8005023613ec1a883570bba1c441fe84af0a76117c1ef896e85630d5c1a982b101ee12142f484af0e2112f638785dd0d9602fa144c2890e1e177447d80be86570014172830506121c5408d84fb02320d5c1a983551266129449e89390a36133c2b787710fda04b403f832b097a14e4206863b0136029c46944bd800a046c27d835506ae0464252893d0a36133c41084210a761b4c2078411174224dc2738f708657001408d84fb06aa0d5c38a81190a36133c410893b0962107429d430582360c144998941127e12945838611127a24ec49384b102850c1637486f50da23f34182832b1352261c0c780ab12410cae3748fcd0206046c00283570aee0cac4ca8953126224d4583869d131a12c4231432b8dd22454272825d1f9a1b44322864302ca1f4c05f425d84ba23c2182c8d711de239c6df867306550b96172830502361ce439d86151142045e6ec833b0d921b9c002811b09f6184430981430fca12bc25b87750a4a1fe42f38aed022d0c1608d873b0e720c12172c11b0e7222ac319811b0e7600141ab835305ca26544c6851b0962050c49889af040a15dc28a893f12ee174447381a701361b4c2f986ab0312200458c877307a22412172c63305ca12f4308811b0a0a146c289814311ea150458c84dd02da245446885d1124d144e08d851b1206150458c84dd02da245446f85d11275) (q (ReplayFast.packedGroup 6 0x112e39d8a8e889310f4116800d028e12944fe8a8f0c0e29d41ee89c8845b040c299852d067610f46f388530e5e08b4212443d889a040a20bc9fd07a22722208c9fb07a2271a116c6490c9608b40a843ef8e8e09d21a9c2cf042d040e08184a5142a040c252834f815229d21a6c3d1010e23fa179c51709d10a5614a82b485db180c30389fe859726fc1e889f2852b17ec17a4273938229ec17889f4811b1c5441d408b81160232067c2eb019d045e2b48116827704ec4ba42598c9e0b2a110c00d044103262c480c8831716040c541d180620742124c4fb0a7508b618e829483f71cec5c1410383f6297c20e8102835f11940d741fb884e040a0d7c317026e058426f87230c3a05941eb8258826f0c5c0b087248207040c0fd8739142e07ec39d8103026e14cc11681af142508b60818a1483f72814081c13703f6040c39c822393ca02ac53b41038e76088c1168dd905c209c4373851f02060924351861102ce2abc139853b05da02ac53642ed895e12dc0558a31143a26fc5298b090bce2bb2139c8230ee602ac5368a1d0fca26fa124c0ab14e508b611180ab14e9088e29989e3035e27820fdc137039f274c0558a42835f1a8c0b38152826f041c09b8739035e1b245a341af820e1ce409b86c905d906b64f383d1136505564b18158826f258c0664115862e1b0c39141078d922932082ca310576287204cc09902b102360468b2d04722bfa046c23304562c4201bc0371099022e11d822f046a2c12038c3a50209012e008807105e5011e2db84a2804316bc025400d801a11340458533087a011c006830d048202ec3cf81cb065a200c16783ef1eca00840d080b30a5a02343a88aa2803702dc65d400d8036011c124800d0116189c116408d8e5e1044398400d8036023400680470a6605441248aeb022a073c0bd8088801b011c18682490f3e006c29981210a5e0cbc0a3834f03ca003404686270d061a142f085d7035e05546ba81f8811b006c045c1fb03e61092006c30d028e0794124830d065e003429781210f3e1cbc37686f10c1e22ec20883530f520234044884d0bc205ec1a6406f80de0f1a00dc04700363672036c351167e029c56740658bc202fa00dc417008e0c343cf801b0b6623f420b80470a66019419886430bc212a2032c0bb061a19341988223039e0d3c225827300d9006e20b8047061a1e7c20b8047061a14cc03289010036088c08385f30c42022619884a88037011c299830d00ca079420b806d0662190c0a8801b095101b605d830d087a14b4198872f01662a8c2084065882e02ec023853300ca088c186852d0662233439786450c8606b437681d90d1207e421c813700da022c0444223861a0cc41a78223035a1122032c0470a66105c225852d06621cbc32286430dda0f5c0ec817b0d1210840df81f9087201943a884910791112e05d830d087a14b419880b3069e088c3a882cf154e1ea2224c1cf0e15006e307801a8447050411142d98e4e1c8c28882d8884b2a4c39a8a8e8177004405d80718bfe258202fc58f1171016e223805f00b601c202fc03908dd016e02d805f103510860df85bf1e31041e0d6842103f1006e0bd81be801b006c006810687fb137427383fc882f09240234405814a02a44ec41fb894a011a0fac1fb0b2e07d21f7caa705e90c564f0873513c905562258aa70f5202fa023c04702aa0c521a8c0a9014a2bc218ac47f008e14b46e78a4d0e722d1c176c0a9171d0ba61d683a1199505563f080cc808f011c0f9847f0277118439d87391729011e299813b008e055423085110ffa055a0aac13b088e14cc262852d0d921b9c6ec8a7909460ba417685bd08920c5405f81551c110c5635d85e30e19011e09d873b0e7211fc5ca8511008e1ff430c862b09520cec2ba413b8a66101423f813b02b2118408f89631ae6109420b413b880a11fc230853302b20d4418d81030a5a047c4b185171ae60c54278862b0cf20f5c15a83ef095a004c78b813a880b14cc39d873908fe056422f840488ff14cc364815688c32dcc39a8b7488bf1b244b18b94882f117c20b8ade88bf029c0548ac6889b14b46e744258a5a1864315867f07ae3d4a211c24b11e5108601b8fae88371b1c2874417814a2caa1a8c31b09be112c39283510e4d048e0918924868f072c1a344118dda104412f87a907ad10462b085650ac6097c7bd43158c32319c18a43e7845e08ec50943df847608bc5a243578ad628ea1aac4df10250d4e316861b017d049e0e5823f03e903c66f881910f363a1a045c01b089a15fa005c00b01e2049a044c08901150d4631586ce85cf13d427b8ae684432a140a180190a6602740a8803f865e00fa0f2c249059e24020ccc209031d05a600a800901e1045e0c48645106502761738169013a2c7c00c409d8032090c173809c819f145c067403f849220da00cc1430032045c2ec814307be006408b8a85086a142c295854910b6188c2e187210f9e0b8432b82c51726134435487090e0a1a041fc8b79007e18fc0e0814515320f4c3f3411782860f7c00c885b08220d5c0a7814307be216c04d800707ea2a14076c1a702da1bec30e844e80332a0c00c8411148e03b41ef8143022e05a65c380a715ed045e0f9852904762ea41628ac102d2045c1a881e5068a0664138829f05c2185c31a41e583ca029c56a82bb15b5) (ReplayFast.packedGroup 6 0x1af42ee82d302fe06f40d6859a83ff05fc2cd41fd941a12c450741f5862e0cf435c822d0e46026c4aa84fc820b184408241f18e761ce454841e38a3609720eac41d16a9026639c833f0a66026422441d38de61bbc0b183f8839f40e42b08ef6817305ac05c41af863e0bd20d6c673013505ae0b582e9077d05ae1cd83a70752333a05cc0b919bd059e2dd80be826f044436640eb801203aa082c105062e026c086864503a904ae19d82c50256082c1718137050e074c05f41378d523d5a095c5690c9605aa08ac2ef056d043627981ae820b119409b8fcd0de6045207ec5e302f6071206cc33b06f613746e1872f0c92103a029ca73060e27ea025c31705b5001e0258053000e0ab406c40ed8c422b2206cc14b05f9021e0528a16800f014c02582ad000d00de34f8462800f014c025800701a2021c06c8037139d03660688405006f036421b85e904962b040b6860f0c4205ec0fc8037037d0366211862102d903461a78a14810f02940fa40178412044a003c05300960ab4029804b000e28240548a5e800f001c280801713ce18240428087035a1ddc3b084991415021e0a481fc802f001c00b89ed060e290a00bc007010e03443048017060e26fa043c1490809001e003807f940a02a4521400780fe285c4f38b33010a021c0a7809b000e036450a408792c6002c04389cf1406027400e8a011752285203fc07f0136052413b8007069e0d2406cc0ed07e9034605489f280ff0d440a7807f02ce088a03fc64500fd021e27c860480a7021c55c804b010e014c4fc8a6501a22a3407e8147138a0f4406c877681fb0cb41f78a8a81b31d842508a7081a3014c043804b06220cb406840538d4e014c4ef89f91422071c0438a6505fe03645468609028e2714115834c81b3021c02989df065e012c18880d184ea2a2a043c82b0c7a012a029ca11015629c2025c0db009604bc025831b010e299c52589fb151e2ea45608a2514720c8415d8053138e08d416f4053951e2b0451c8ba9144a27ec18e81491ae615e44f080530696284c54182290039021e04380d1148228144f682f11372258c0e740d1810e03444f88a0901b22ea450d8ac1145e0aec12d87bf0f821df43b980fd137a1f945308271053e13f41ad40fd958228bc0a48d7313ae014c1a5847314c5036653480d1810e03f45d480d113ce27a4118832305f204144d88ac113d60aec1a287c10ee604ac3f280d9021a09ca082c149020903460438607046e03441288277012e34fc0a780532072026a068c0fd0a16047c6f683671ae61aa402981f10a520d2c27881ff01a20fda07ec0fd13f904164e680ab13e503f604380fd0482285207ec08712c601b2043c087148227b43038085082626e4281833707a1021e0438ba901fa27c450d8237019e2b0419d8193145e1b4c3d787ab029d03f60438ba9082609dc07e89b113d21044560833b03261dc44f5830d0da61d243d6815e81fb08ec13b8ba90c0e0bec5608dcd1bce10a431d801901fa078c28183d1069a1ddc16e8761068a0fa41e7810483c726d414689b681fb10a430382770f7e1f043e287eb0ee61e843ab88450596078c33683cf0a42030407e840c88270c742bc44118a062daa043ca690af20c744fe8417139229d430387770a06021c1e784130ae10efe74a8ec3074633821a3cb61057a219218dc04b0636142c3fe857905fb10140fec9cf03eb029c505408d84660f9c502404b81b60234221804b03ea27c4534814d158212944de8a2f14c6116c0a587710ce2275a0fac08d009618dc22181f513f6053420887770ec20bf20fac14b067e07f40fa8347014a1ed21a3c2f1068d07d60a6814b03ea273a1a3c9cd014a279a0fecb0d0c06053413b809703fa090c69f430d93e6029c4e641fd8cd6199c6ab8d5d0a8e10ec1df8d5b070a31fc6a7802b0daa07f46b186f9139109de04280831361090617889c88097012c0b78a688097110c0a6804b029605bc4f1404b809602940fac9b3142a217456084a50ee2280c3388a0e8097053440182410096072c1868f67161a0d1c324864b0d2e02fc0fa8aa304ed110e0a5817794ee029c4f2408d9eba05dc0468a4114961404301819913a605244dc885d01060cde3bb87610932290a0ccc0a71485023639b8a8f033202344f042fd894229ca046c149138e299c3e6877b0d922a0c04d808d05db284c0548a72811b05244e38a67023229cc290808d0886111453d8507099a089423641779eba29ac5488a4f15260cdc4f281491396140c0bb89ff05da0f4404387770ec2126453b4177958205244e582fd0d9228f41908a9114d608ec3e687730f82057c1a281110b8a0aec0498a2902ee0c4c0938449942e0d260548a76866f029c53b4199814e29ca005cd730c3a1f8428b8465063a047c19b81370332002a154c5dd017d07560d381d50ded05962c58536826f119409b856105510456377820902ca0452154c64508b1096e17d832306910956299809883ab026c321821d034e0cf4090868f0d2e16b417a825503a90936186824c80171164322825b055205947a48765001607520ccc46503321874393443d84722c4a12ac5c502bd045e6b98517126a165408b8166845b0c4c35c82051632186427141078b760952081c103020e08b46f3852d1b9e07ee0fd8b64845b12945348107845a10f422486c9020e)))) (q (q (ReplayFast.packedGroup 6 0x1a0c7c3d70c86026a0c6ca511fa100160028360831300144ef4185800a27e20c0c005142105ae00284ba82c3001425f4155800a12e20a3c005098105060028b5e827b001457c413b800a292209bc0051445046e0028a808233001451b4117800a2a32086c0051515040e0028a5681b7001421740d9800a2d0a068c00514e1033e0028b8a800f001400340cd800a0a2400340b98172032e19d819281730f946e6409f813e10f45b940a3817205ac05183bf073e3a7a051c3ab16e102861f9859a813f08ec11a8b2681330014108406b870a01aa042c00501b5020e2cc81c080a73bc41b4403f831a205a006c23b046a27ea005c32504310016005873b010a001412b400b81a200fc002800b001a020c4b1880d15a1003604280d1007e14cc09d8963040d002e04c8083001a0214068803f000a2d2c568800b00a5020e042803f03e1003604280d1007e0014299813b0146081c04f83170d8a014c04d89550c92192c0fd816101061c8c2ff80a107ba032c067800d1669028601f8b68810b034400280cd020602846e7844d05d6137456b8af10a82183418b86c5158a2ba43938af5010a17fc06540a181b2001406880cd0206079411781170c22183408686c503022ba41738af50a36109c29d80a110461f343d08a970fc235cc56285ff05f6102a08bc00501a2033408d410381b21ce406680d1000a026456c40d9807e0334068800501322b42068c13d007e06aa067c03f1625028e5ad873b169900fe04c80050146045c08c810301b200fc09b40a3822e040c58380d1000a12940a380cf028227a450f8a21014626d20a3c119000a014c09bc1e5023702a456941198232045c081813d0a66033c0a84119800a081208bc0d1000a0902068c09901a20c3c19882750207001451340d18a6a0336002821d00a5032e27b83db0db60772051c51b014502863b98823014a2bd429d408796f218fa01dc5c317220562005c0d9019e04ac06640058016001412a400b800a002c0f84005807605bc01d8005153e021c01d80050dea051c25282610a66050c28d80a104b210b44e589ff037a12bc5a9815f044a04dc23840a1801600ec0438147094a050c548851b013614c47b68005050e178c59889c713f608dc0de8a7b095e089416a8712800b021c198800b04c2001418880a0814712c40de40a18136069c29885a90bf2176a002c087013618ec01d86f5028e002c29980a304b228f450b80a1000a27fa051ca391426028400289fa810f00ec29a8087019e0bf2043c03b0a6a0c3c54d85330146096400580868147002c2ba403b801600ec299813b02aa00ec0d5409f957e1cec555403b813a14c40a3800b007616d42768b290206272459d81e3013e06f411089f6813f146c1248823151229f2002c32704a60c0408c81e70102071c11587710eee1edc3d387a309b21c5c38c820f03c2027c051815d030a057c00280f7019502764f180a714e900ee212800b84b60274005821d0dea183c0b685dd0a623db404d8643034e16ec12782d5090e241c0e1803b0462046c0c4409d80160874068400b84b614cc0c7800b022e0542005c9e304c2096c0c7800b03ea2e4429a8d7305e602742ff8a3b08e627f45348a750efe13dc042874a83eb00340fe824c8017063c299800b02a1063e0c7853483131c4438985990311063e12d830f03ea09740c7844d10a2091c15c81430da6278c36f8a3a84bb01b40fac25b061e07d212dc2550356087403f87390891095e04c8a24810f021c18a4241944a1cd451442378d3e12c420442318d0a1a2432182a8806f111401b422d8562069a0fec331062214fc31285ad09ba0b6440c408d8c9e0232007c61f001d05ae257816a830309840fe40d781ae06020b2c03102c908a67188e9f04ca36ca112c225013508661908adc84131ab410c40cd8e7629044f689b906ba290a04cc533019a055c13081d5013106f60de8248819b08241308099019a08b44068147045108b6299824302b10336104826101320ce42e580cd101a08a610e81f0819b082413080990672172c066422396c20d1c15e828f04f9086635e82870135006e59c801b16ed05f60be828a8413098404c821d04c2026410481d586160d4a074c44701d102660ea809900a60794299835110c6029418a420b8bda0712104c44b149907c60f8820a840f2bec39d8ae283fb07f40f28053056507f60fe8205814a07920fec1d5094a014c4f14099861602620f2ca0100a628540ea830b139e079450981f5866209d20f2c735142e26bc58384a50aee137450681fd141e280c5d08445065203ec10c41d580a606aa04cc2cf11f1014e0298a0100a6026450a8a130e6a07d450b41bd8fe2079a04cc053013228041118a148133014c04c8a0483031a6412f405380a602a450e4141885a0752087c1bd00760602050c9c70e6a272a029c20900a60d3a007c433001d014e02985330616051c0f240538a622e8404d833d0b960284102810f044614cc1a4825900a6299a087c4a50a622e8404d833d0b96028410286d3028e0c2c0908223028217e42fb82f504ae08a43d58abb0a66043c28d8b31045a081c29d422d8a6612c45a9825914f5081e41088230ffe1dcc10380a9156a079c5904229957a2de43304223867a0c2c13a42098132293404c820903ea082e52787351495082637a860f02da) (q (ReplayFast.packedGroup 6 0xae1238cb4804f096c0818e4c800b07c41b4400180e6009c0e28073193600046ed802b1bca00146eb80b70002376c0398c9b005637940028dd7004e0b62015c073193600046ed82bd00e6009c0dd820b0056001c218810c805700ac0aa847716f900ae0008ddb009a364c0868dd708f6059c542402780e6326c0008ddb057a01346c9802b1ad201cc64d8027009200046ed8dd508ae051c0358810805701cc64d804d1b2600046ed80bd1bba08c46ea802b0b0201046fe8161022e202a020c0bd1bba00046ed8073193601346c982311baa01c46e080db1bc60124151804108ee071c3aa40bd8002376c0398c9b057a062c6eb8073193600046ed83b11baa000c01580db1bc602f422881aa817b09fc0398c9b017a072468a41558002376c0398c9b000e043428483d91baa00ac2db8bfd02aa2a1422a849b1bc60f4c2c8868f017d062e0398c9b009a364c02480011bb6096c23d8005000e05846f288091f0e0a642d18ddd0e020434542852702f101360398c9b031a00046ed8dd502060f140c58ddd000e10c402641ab828e202c78281f1054106360008ddb00e6326c6ea81030316377405bc3b1016d0136026810c8317001c1ec8073193600046ed82311baa062c01585811eee3be414f418b8b8e01cc0008c9b1bb608c41e485a11eaa3792039c073035e00046ed818d1bae06ac0c581c70fb1062e039818b000606bc201828e835700040d7818b031a0f0c6eb85b1034a37020c6c0730316000c0d780011bb60ee46ee81610ef220e40c64155835605520e3cb5702c106ae77d82a080e7062c23b8072831706bc0d58007031606be0008ddb035e375c1238dd4837f149c4b341af86ca00046ed85b71bba0a146ea418d8cca0a320b3c1af0701036e22a83591df6051a026c5e70109000606d8ddd02ce00041de8c9b1baa0ebc6eb804d0056160402080070ea60f6416e418b8866021208bcf0503e20a7a000c2cb02ce000426380728003059c0008dd7076e0b2a000c0db06d603c403980db1baa000c0b38ddd08ee045c2d18299051e000420a841f0315045e0b380db1bba168c2c087631072045c15440b7816e000a0b3c16701b606fc06d8ddd02ce326c12e8ffd1bad059e6ea818d01b637740b382491bae1db41d98a50831b036c6ee81c71bae09246ea416781b6377400182731ba9036e0c68dd701b6326c1e081670a8e036c64d8295078210fc2f4810c852b036c64d83c1031a375c0b3c0030482375206dc18d1bae036c00183bb049a375206dc18d1bae013412b8dd50056036c2a581f105bd036e0c68dd704ae0b6c2f28dd50056013417182950faa1f5c782873f03e20a7c06d865902ce3782171c02b04ae01342008de1082a059c16fc29f0fa201ae3ac806a82cf16142c48ddf1bc617cc47e816701950b76782829e85b702140c68dd70bd6095a162c1310b3d06360c682c5000506362a3818c858b0ed423a82c485b33ff40dd418d88ea0634165c003016e326a162cc9b04ea37520c6c085076a16dc33a827903190af60818dd480f3196c03c83fa82cf1a3c0b342bb8c5216643904107820e1cc215cce131c02091c6fc42b79ca639841238e688567394412c8e4c856338841238e1e85530e142e74161870a0582150c38506c50a7e1c28f8a82ab0e140aa4147870a051a14cc38506ed0a561c28fa2851f0e141b9428d870a174a06dc38501b5040e1d1810285170e9408142858742040a034c069020509f620c810284ef10ac0814275873e040a139c39d020509c61d4810284bf12cc081425d8732040a12dc397020509661ca810284af0e4c08142558722040a129c38f020509361c6810284930e2c08142478712040a120c387020508ee1b88102846f0dbc0814231875a040a117c3a7020508462e481028323064410841e78b4a079a115c0510509018e1d8806281db092c07640d5893a0352025c04b013103ae00a80ea844b0a6400c42239bce1b2417e42218736040a021c72700861c8202bc05708f611e46d64191832236ec2408eca8433369c02b847d1cc508466dc8eb308fa3afa0f1c1e30422194467780af1ab9084667880af1abd078e0f186550cbe02bc6b0420f852a13c2103c00d1495028e05183cb020508161b6810283fb2c0c0b141fb8b8a044404840f1878e03c408141d38446040a0e0c35f0205066e24584d7091104be42681c08227074c0894103833607f408181fb137604bc52e845b13de05bc52d41fd8ee21df40fe8a5b040a040c52a8473158228b2102c103029627520fec4a514b507ee0cd814d0205066e51f819b140e02a4529419b82060ab452d819b0256001a0e1c627038507d621a8627084507c61ec8006835f137c6cf41a19ae6413c22781588337296439b8a5c81af035c0d741958e02129a030c1a100c202140f88c9e80c3068c1508061032a066c343865d084107c6284800683cf3fd413241178c9e021201dc085022e00ec00341e58f561eba03ec07d05e9054616a81e502a10456199811483cb0c3c10b41e38cbe195467940658bae01920bec17d1db50786314856c83bb293439b8a92838f0edc6cd419188f211ec6de40f1838e03c40c88826838f03c40e3839f070e33620e3cccf07263a2a094c279070621ca031c15f0266018c3fb8572818303043af8128838710d434441bd94e6029c4f041ab8862) (ReplayFast.packedGroup 6 0x399407986a11b52007c6be846901fe06d40dc85e50012013406c8e650b26000472785911cce03cc3508da9003e35f42c7856107f204c45c08f2301d6167c16785fd02be054a00fc45d003d002603b80088143151c04240778a8e0382031c0771cbd00262c981b50372163c2c885e10bca178c05080091cda39ac65d8e51049a397c042844f00c61c7457e80a7171d041e03581f68203339c0818ec481ff158c2b0804d1cca32e41268e5d01fb2e04791823d092503ee07d8cd5195a301467240fb849a035c2f88e3a81e732e41268e5c81db3ab41268ce28197032c66d824719d503862f0808481b7380c1268ca481b3179413b85e1006d00fe2ab85af007e215a06bc24d04ea3aba068c62905761b0435b859a807700ec7588ce7049a3a6a067c383102a1cca03ec07d09e1032e081824d1d6902f604a8ea4816f000c5bf8035199500ee01d8e8f04ae334a01dc27500750296083872e814301347288e6504ea32ea04cce811cea092473d4095850a091c75c409380162a4a03cc07900ff002c53a407980c2052c00580a713c50186005810c806f002c547401d83ba2a3a005c061003a001c17e800b017218b419580788017002c0a682fd000e0ab4095803702ee1cdc0de40378332274a005c14f05fa02e400584cd05aa207a005c223000e0894144800b04be276c0538a6c80170cfc1118007044a0bf406586d30172178c0958ac1001600dc16887c68017151c17e80cb0da6001c156812b0a522b042848223193e042c257807f00160cfc11281d5006f025404987b513b6279401b89d081270ca407d8092812b26dc5198a3d006e2862049c46b116a1dfc4fa89c10cd229fa005c00b148e28ac4e987cb1489002e39b800a80ff28e44f08a830f9629ea005ca3d13ca002c54387b914fd01e60b7814e803b01840c48079003a02940c0401d830a0544111811b031204ec04c8235026e007408c8d65010901e6030816f02ad0186049807f019602e42f1800700f218b41448ac103960cf4111815f0222213411f817b043603f40fc82a30e060284030409380fe0874042407f80f201fc049816f000e01e40b68159011e03b2049c08500ff001c03c81f30296024c17684490e6e01fa046c08d07ce292a049c00703ea01e619e800701260a240c980790266057a03cc093000e025421a833d03261b94370809b0512151c0a4814b00f217cc0f08aad20720b2438982d3019d01e60498079067a064c370809b016e1be42f1844f050e112205bc093000e025421a82890a8e052c0068149013601c4128812b0172034406740958126001c1448509193e1bfc05b40798126088c003809b0512025405c83830bc602dc04980bd012a02e42f182230136001c14483830e3601e40a580d10292033a068c20903fd033e19e81930a62003418f854700e2084c2ed40bd867a025405c85e30446026c00382890706192438d8079158214242988121155a02dc1f584f1029605242a3800d0e2601c410982d301ad02de560822301e202ae40e815e812b2b040a480070e3601e419e81930dca026c28485310242088c32681cf1c1213ac0fd815e80f30cf40c986e50dc2026c1448ac10a1214c4156843502960b040b6864302c605243078079059a1bfc37d809502fa05fc0974095863e176a049c085043a0344054818080ef32ec039c24d1ca101c615b82b304920a1472f406b85c219f2032c433000d0036103800d047227b202fc08f000d01560248d591aa6091c6a640498092352c1248d50809309641428d48808301ec032403b99ba09046734029802e190c42a402787be2cbc1198b728013009c5c08477004e013402085b70002056c7918c09008a00ec0148cb5174e2e8c65f8c93006a16340048c8708ae03140b5880b10123c1479a82e50aa60da44d280e100ea01dc08080ff07c2098c136812d06521d0a004c0290b6e3c8c0048cb50b1a00d47fe8ca71812324c65f801502b6012402f8cc500aa330c383827f01e635cc31c405f994e1c0477a86751982087c10680d9168210d40e08b36809300a465a858d006a3ff46538c09192632fc5d2815b0ac616446618455009201540358cc480ab115414e85af0d1a159c4278f0510920c141bf8368809332fc65a805f18e60f8c0ef8b1b164a0ff4275819480533ff4604847702063694610802900aa158c2c88e59012a35ec024806b8b6e3c8c004801300ca126c1f88139012501961f682b480ab1c0470f8ef50cea087c72b820d142900a60148e551b4a387c72d8587053a16bc02a87950f321e243a081730ace1b741308e590d16164438386ce8077009c7fe8c09009a0104223803b020601943758355027e369470f8e5b08da0a74383806a80cb009c020804d0076127c0818c2100ca001a01dcffd18122e9401d8701093e01940318ba50b6e3c8c0098ffd00e2126c283843880e30b0c10f806c80cb1c04223850f12ce164434783d300ca3bd201dcca719261bac662813f053a01ac383883f007501ae067813d028202ac08a80d88083009c0008041009b013413882211969013665c81031c9d01062c785b70cf617bc16982d50e021c1c0208103000e0fcc024c0af1a6901062db8cc5008211dc23e8b7b19250106661868d0cf602142db85ff0022001c1f58cb500323c8c0df845502d20594643402b84b600aa013c027196e))) (q (q (ReplayFast.packedGroup 6 0x2e605c8060819321cc03040c3880e018205ec2ad00c102ee0848060816f2b0403040b58bfa0182058c85b00c102be7e48060814f149c03040a18986018204ac4cb00c10216263806080fb141c030407b8a52018203bc52b00c101ce21a806080d710c403040698a860182031c50b00c10166284806080af015c728828b1975015e11882851969014e03080070c9e00743148617002d0076005801c80a30c0c030404d8676009a025c54700c101061e481d2807b0184286811f07d6065a01dc14d00c1000600085ee8057018c01d802b1c9900ee031802b020632da019c0011de9009e0008482804b0cf4025402188ce365a00fc07d041d006e0a480608013015c10c40038006025405e82591d19000e7508ec904923ad2000c0d90002163c2c885e10bca178c042844f0006067c0d28ffd0076013438e801f01e6393a001c0090bc2006a000c0010b26163c2c885e10bca178c2bd843f08760f642848021000600940138b811812158c0198041195632cc6548cb1007a3262020c069015e040c6948e27182638dc6e28da10082126c1ff829b1c7100ce2b1806b00d202bc2a38e2b1b96305c7238da31a5a01041ff849b05363922013c02700b2014a013c027006638b2012c43b07b210fc0cf8ffd004a009c0198e4d016a3322012c02500a2151c0398e5e80a3151c65d4025889e02d42a38ceb0c82007a001c5e10bca10fc2c78591089e008400085930bc615840db81a506ca009400185471c8d000e2f185e50bc216442c785930002008421f844f036e06942b08365004a01440018e2480a31c745ca866300ed009615880511c6a009471b4051848e014203bc5471c45016602c806b8a8e32ba02cc24d0a8e38f2029c5471c6100ce12d8cab033e00cc01540519c52371c7218e41007b1c742a74027820612bc013824708aa32745cd8cc6804f00f4013404f91263e0201fc03506d100f601e8cd3048e337201ec25b02063a3a013cea31d6e093467640218bc2179421f81830012006e2c78591089e178c00e4009800217847b386fd048601ac10b4003800601b40a580268007089c000858f0bc2178c083806b042e027a000c58f0bc217942b181b90346000400180090036030c05880b5196231fc02880850a8a2e04604804108ee126c64b803d009d006e00081b90b26163c2c885e10bc6014c042844f0cc6006c5ce8b94803700043318021034606e42c8857b0686076c3c3878b1dba20f400d854d0c16155408e871d196500f614e803e8043178400085e3010a16442c781b9016a00ca004c5e1010a002400081b90b1e16442f085e3089e00cc0108e8f004a3a32019c44f19a63344012c6630ed500862f2858f0006002412d80210a8e3a82010c5e504b6178c2f085910b1e00040018009089e151c425801f8cc62e52004c5e1010a00242f2801f0206093400085931bfe163c0dc80cb06861e2c41e81db0b22009475b401f800206e42c9858f0b2215ec00f8c9d19ba336c01a83430f1e3cc40108cd708aa006c1b440218006151c00185e10bca10fa00fc003034606e42f085e5048e007c0108caf001210fa00fc7c90f0e007c00180010372164c2c785e10bca178c2b1857b003600cc01a834302e620bc1b48ceb04c231fc228816901de20b401e804109a6135428680230a7a048a019c1b901423282010c5e50bc216442c785930372000401080591dba0a4c42c82010dfa328c00081b90b1e178437e8cf303b60d0c3c5883d004b006c33180248043016406d8cf5006a01dc101401f8002068c0dc85930b1e16442f085e5004200cc00f80db19ba32cc67a82031f3e01de3c38edd0526216410086fd19f100866458c851906323c02c803504061e1c76e829310b2080437e8c90803f007c22e8003000206e42c9858f0bc2179464e8cdb04de076c4218174803f11740198001034606e42c985e10af6006c1b487c90fa23b7410a80dd19320164149885904021bf4651401b87b2178400185e5087500262a380038002068c0dc80d90b26163c2f085e5000602dc00f804d04061e1c76e807b0bca178406c81b9034600042c980030036002400f8591007602dc2c7804d04061e1c76e80210f1e3cc41268d8703e20322010cccb1c5e3a1c2f8829300ee3a6200fc01b0012164c06c80030002068c0dc858f0b2217942f1857b0d42007c74b8ccb1c5e3a6c6c08db103b6031401081d11d3a114424a84d2803f006c350801f00a702d4000401f803600242c980d90372000c2c88ce7191a007c64a401b8b2603640dc80b7000600040da858f0b2217942bd80530202006c6718cdf040611543c78f310009006e02981030035014e05a8cca80130024003404d81da3a5a004c0090b2603640dc80b7000600040d1858f0bc2179402683d90af6114402980bb01ae1e542f880a70dfa08041498ead1d0e2e6410140d79e0a1e241b482031d2d014e2bd8ccb00a601ea05dce2f049a38ea053c0d71d3101ee6658cd5195a03ec149807784021bf2026c58f07f2178c2f284d50f6601ec01e80010b1e1784026808f01de0b3c13d81f70119013603b8090801317942f184690d42163c2f085e50ac200241fc8b811e4609e4026808480ef0534006404d827e0b12004c009036a02ea004c5e50ac6158407e4001836a06e406c85930b2217942f180010012393c733804d184a) (ReplayFast.packedGroup 6 0x542de849702bd0036127800d0026053a006c00d00b603344148003001b01fc01d8051048a003400580a916810036019800d0cee004c127809b029d003601c80330bae1784009805b00d2001c00683d30069003603d803b01b617fc006403988a2004402d4033800e00cc01c83650c0216f406440398076004c019807707f2187c06e85f5000600d60448009029d00ce019827d00fd00ce03d801308a200ec05180f100d20044247803309de00d43fb8e09047a01bc5bc83f90ce602ca01ac07b007603c4051845100221254395403381e2028c0198c57092500ce2498baf05163102018c063008500be05e804c805b01f4068402180c603d200ec0630ff9005e01d8688802b00ec3434013803601b2008c00b09a5003600881fc8013063c0d3400580f2000c0d881b7009e0064002800b00650016003814f001200340468319011e049a001c079002e000c01d800d000e07cc00e4003802e00ec030804b008201e400c81b301e600c48208453008a01740d4800504be001c1ec80590006064415c8013048e163401a8c4f008e38fc01f82970f920ffc76e8ebd06ea08ac0c3868f0b3a3aec10080210c9a01ec70440139d1611ec6da40038082001c01d80372082017400a80130072114c0d980f3050a09641088daf1be638b41ba82970f2a1e643c48f3d057e098413487db02d23a3c233802d00aa05c401e8002805b07bc32f8002800b0104820805d08a606cc0798071005a00141328229049238f2016cdb7049236ca002cedd106201040d980f308a601c48208013007200ec002804903de000c2be802d0b464062016c0412082017474480fb1c7900163ca87891e0a0104820805d008a00b47448dff0b0200bc002402d80ea1e5c3ae87950f1209241028e311bee05742c1802d05ca3e0c07c81d7015a080407e40718082410402e82b91d663a7c6dd8e450b1a00d413587951e0a1e24002c17304c205a42288004806301e400c804b00820184018810700e63acc74f823b046e01c415c84410f0e3b740ce8e4504d6205c0428dba80e7012c018804100c201cc0d482b880e7012c018810704ce018403c801904be01cc123847b1b6a01040ce8e3306fa0216148881c80e73a2c03882b90b1a11043c78f3103e200fa038c1a9008100c6025804100c201c4080828504b200c40d48df28063096403c801904be012c0208f7904ce00c4157878d05221da407180c5103a011a038c04b008201840398071010a37fc7bc82670f0e1e3479e80871b6e3e040888291057d021e76e804104ca067471e4085809601040d4806080e30924025807300f200640208061035206740388e3105220a5c40e8db280e7360c1248d8880e309242d1823b1bee38c41a088168097012c00b4061802e012c0384017800e02e40788061006e01e400584d300fa03fc06886c500e6014c00b4073801601ca030c06100da006c03bc08700df092c06b406180f2002c01d80b909a601bc0738061001600ec039c35705ae0262037c03b07f2187c06e83d300f2053c18480aa80d7001c035820500fd01ae00c8b910285005e76a801680bf017c0a7406580f6003c19e8c090289000601980010191017e03b80d8807701cc0034029814203b200fc61f000d003e036805f013619bc0d6833d034e006c090806b00f201ec061806502be3d5406a80d30052003c30e8621063e007c1e1402980f6030c0d3815f01aa02f481280cb00d601e4153805f013619bc32181ad00ca00a41eb85c5050200ec313810e80d701ac02f80cb00da041400d80790bfe02f404989fd139229343ce8a1480d701ec02f80cb00da069c04d86450c86016c042833d0242189c18981d9014a1a540e6803a80bf17ac02f403b824201ec15a803a80bf001c05780650d1201ec061805f00d6031c04b81a7045a01bc0af809101aa03ba035c0cb003601aa036c0bd05f901ae05e806c80bf017c0328689049e053c032868903d207b40f580b100b6021434086450c8601ec06180cb0242069c19e901502161a5c31c859b017d007e034801e80b702ec00340479b720a146d7403b80d213c2011c0a1014601ac081804101c2008c03980b5088e01f405384f107a60fac1f6804701d60de401d81350039015e128808b00ad011e05080410fee078c01b4023816a1acc22380a100fa1b64072841b01d2029c035807300b6011c020802309e2040e086811318ba040c622411384620a2c621410d97662ec41428baa80470f4c1ea80bf06f2008a085c07b0149026604c810b048209cc73f410b9cf20954739410980c6138200ec00700e6007207fc079003900062d9800081fb022c128807081e703fc07e405780ae394c7348103197903b6053807d00b502e607980ec809b01ec05c804c820f04046c640ff81fe3a0c1238e7881ff0dac12480fe81fb39fc73982851cf903ee2c280fc81e703ec11780f281f703ec12982211d1503ee07d8e948203040412382851b1504066c282591afd03fe73b82591ce503f632f81e681f7091c75540f381da09641428e8681df01640928eee808f029c0008033008d038622380e081db03b47498e8904aa3a7a076c0ed1d52092476140ed848209cc759406182260182014c02900c10386141806081bb3c1c03040db8f66018200bc01700c103660bc806081af070c03040cd82520182065c0cd00c1)) (q (ReplayFast.packedGroup 3 0x2932004c00901fd001600480368007002404f4001800200a40014001805a00040028b81005e0042002c00900f6004c02040018012088c0008022800701ec0048d9b0006005401380b70156001200ac009067a0012009c0cf0676015a008c00901160944015400f80120254050800b045a00040014009801e0022006c3351a35002603c8011002a004c0a7800d0012000a006c00d0022007c00b401180f6016c03484af0026053c457803b0bc2175c008805100d6006403f8521034e026c0af86430da60b1c31d80f7079a066c402874f04fa1032008c5e100b6004c0a7800900210056009814f00ca016c009814f001a) (ReplayFast.packedGroup 2 0x7900120004009814e8003001c001801d0026003c02f80008007002c00989c9000a007404d81a700420bdc008800b00061b4c0128a7513fa289c53e841f0102037c0f280c11476019c3778053001a068401882ab054a042404140138036002c04e40118016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24523 : (runProg 6 (evenMask 217) (s24523,get4 s24523 0) p24523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 51] [12] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h7 h8 h12 h60 h64 h72 h76 h80 h84 h98 h103 h127
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1148,(R (R Z4966 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1983,Z6369,Z1983,Z1983⟩,⟨Z2742,Z7533,Z2742,Z2742⟩⟩,⟨⟨(R u8 Z261 8),(R (R Z4075 u12 12) u76 76),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1351,(R (R Z5042 u12 12) u76 76),Z1351,Z1351⟩,⟨Z2209,Z6729,Z2209,Z2209⟩,⟨(R Z2887 u128 128),Z7706,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4340 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1506 29),Z5421,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2337 45),(R Z6907 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3087⟩,⟨⟨Z934,(R Z4635 u103 103),Z934,Z934⟩,⟨Z1815,Z5807,Z1815,Z1815⟩,⟨(R u49 Z2525 49),(R Z7249 u98 98),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1198 u71 71),(R (R Z4985 u12 12) u76 76),(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2042,(R Z6454 u98 98),Z2042,Z2042⟩,⟨Z2773,Z7569,Z2773,Z2773⟩⟩,⟨⟨(R u8 (R u7 Z304 7) 8),(R (R Z4107 u12 12) u76 76),(R u8 (R u7 Z304 7) 8),(R u8 (R u7 Z304 7) 8)⟩,⟨Z1394,Z5121,Z1394,Z1394⟩,⟨Z2235,Z6799,Z2235,Z2235⟩,⟨(R Z2967 u60 60),(R Z7749 u98 98),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4415,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1554 29),(R Z5481 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2393 45),Z6954,(R u45 Z2393 45),(R u45 Z2393 45)⟩,(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R u84 Z1023 84),(R Z4710 u60 60),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1832,Z5978,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R Z7322 u98 98),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1229,(R (R Z5003 u12 12) u76 76),Z1229,Z1229⟩,⟨(R Z2082 u72 72),(R Z6538 u98 98),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2809 u63 63),Z7600,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4171,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),Z5212,(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6825,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z2989,Z7789,Z2989,Z2989⟩⟩,⟨⟨(R u80 Z756 80),Z4507,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u64 Z1621 64),(R Z5569 u60 60),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2472,Z6979,Z2472,Z2472⟩,Z3318⟩,⟨⟨(R u84 Z1039 84),(R (R Z4914 u12 12) u76 76),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1864,Z6046,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z7489,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1307,(R (R Z5022 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2158,Z6654,Z2158,Z2158⟩,⟨Z2853,Z7654,Z2853,Z2853⟩⟩,⟨⟨(R Z481 u12 12),Z4231,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u93 Z1484 93),Z5262,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),Z6857,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u127 Z3026 127)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4556,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1733,(R Z5709 u103 103),Z1733,Z1733⟩,⟨(R u113 Z2506 113),Z7027,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3395⟩,⟨⟨Z1116,(R (R Z4933 u12 12) u76 76),Z1116,Z1116⟩,⟨Z1941,Z6186,Z1941,Z1941⟩,⟨(R u84 Z2667 84),Z7508,(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3725,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1160 7),(R (R Z4970 u12 12) u76 76),(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨(R u7 Z1995 7),Z6378,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2754,Z7540,Z2754,Z2754⟩⟩,⟨⟨Z281,(R (R Z4083 u12 12) u76 76),Z281,Z281⟩,⟨Z1355,(R (R Z5047 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2213,(R Z6754 u98 98),Z2213,Z2213⟩,⟨(R Z2892 u128 128),(R Z7734 u98 98),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z556,(R Z4358 u60 60),Z556,Z556⟩,⟨(R u29 Z1510 29),Z5436,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2357 109),Z6912,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3094⟩,⟨⟨(R Z959 u20 20),Z4651,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1820,(R Z5828 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z7258,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1203,(R (R Z4989 u12 12) u76 76),Z1203,Z1203⟩,⟨(R u8 Z2046 8),Z6470,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2777,Z7579,Z2777,Z2777⟩⟩,⟨⟨(R u8 (R u7 Z310 7) 8),(R (R Z4114 u12 12) u76 76),(R u8 (R u7 Z310 7) 8),(R u8 (R u7 Z310 7) 8)⟩,⟨Z1405,Z5142,Z1405,Z1405⟩,⟨Z2239,Z6807,Z2239,Z2239⟩,⟨Z2973,Z7769,Z2973,Z2973⟩⟩,⟨⟨(R Z692 u16 16),Z4435,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1565 29),Z5516,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6961 u98 98),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,(R Z3209 u125 125)⟩,⟨⟨(R u84 Z1027 84),Z4715,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1836,Z5986,Z1836,Z1836⟩,⟨(R u49 Z2587 49),Z7335,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3843,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1238 84),(R (R Z5007 u12 12) u76 76),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u109 Z2115 109),(R Z6554 u98 98),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u127 Z2828 127),Z7616,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4194,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u84 Z1444 84),Z5229,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2274,(R Z6839 u98 98),Z2274,Z2274⟩,⟨Z2993,Z7818,Z2993,Z2993⟩⟩,⟨⟨(R u80 Z807 80),Z4527,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u80 Z1644 80),Z5602,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R Z2482 u128 128),(R Z6992 u98 98),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3325⟩,⟨⟨(R u29 Z1062 29),(R (R (R Z4918 u12 12) u60 60) u76 76),(R u29 Z1062 29),(R u29 Z1062 29)⟩,⟨(R Z1868 u98 98),Z6066,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2634,Z7493,Z2634,Z2634⟩,Z3632⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3889,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1322,(R (R (R Z5026 u12 12) u60 60) u76 76),Z1322,Z1322⟩,⟨Z2175,Z6682,Z2175,Z2175⟩,⟨Z2859,Z7667,Z2859,Z2859⟩⟩,⟨⟨Z505,(R Z4242 u60 60),Z505,Z505⟩,⟨(R u93 Z1489 93),(R Z5282 u60 60),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),Z6863,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u127 Z3032 127)⟩,⟨⟨Z900,Z4575,Z900,Z900⟩,⟨Z1737,(R (R Z5729 u60 60) u103 103),Z1737,Z1737⟩,⟨(R u113 Z2511 113),Z7203,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3417⟩,⟨⟨Z1124,(R (R Z4953 u12 12) u76 76),Z1124,Z1124⟩,⟨Z1948,Z6238,Z1948,Z1948⟩,⟨(R u84 Z2672 84),Z7513,(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1175,(R (R Z4974 u12 12) u76 76),Z1175,Z1175⟩,⟨Z2032,Z6406,Z2032,Z2032⟩,⟨Z2762,Z7544,Z2762,Z2762⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1360,(R (R Z5052 u12 12) u76 76),Z1360,Z1360⟩,⟨Z2218,Z6760,Z2218,Z2218⟩,⟨(R u113 Z2927 113),(R Z7739 u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z562 u76 76),Z4382,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1530 93),Z5460,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),Z6926,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3103 u128 128)⟩,⟨⟨Z988,Z4667,Z988,Z988⟩,⟨Z1824,(R Z5863 u60 60),Z1824,Z1824⟩,⟨(R u113 Z2550 113),Z7307,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1210,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1210,Z1210⟩,⟨Z2067,Z6486,Z2067,Z2067⟩,⟨Z2781,(R Z7590 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u8 (R u7 Z356 7) 8),Z4132,(R u8 (R u7 Z356 7) 8),(R u8 (R u7 Z356 7) 8)⟩,⟨Z1409,Z5159,Z1409,Z1409⟩,⟨Z2243,Z6813,Z2243,Z2243⟩,⟨Z2979,Z7773,Z2979,Z2979⟩⟩,⟨⟨(R u80 Z708 80),Z4455,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5543 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6966,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1031 84),(R (R Z4906 u12 12) u76 76),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1850,Z6002,Z1850,Z1850⟩,⟨(R u49 Z2591 49),(R Z7354 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1251 u72 72),(R (R Z5012 u12 12) u76 76),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2136,Z6579,Z2136,Z2136⟩,⟨(R u64 Z2842 64),(R Z7645 u98 98),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4203,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z5236,Z1452,Z1452⟩,⟨Z2285,(R Z6843 u98 98),Z2285,Z2285⟩,⟨Z2998,Z7844,Z2998,Z2998⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4538,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5626 u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2493 49),Z7002,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3351⟩,⟨⟨(R u93 Z1082 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1894,Z6078,Z1894,Z1894⟩,⟨(R (R Z2652 u20 20) u60 60),Z7497,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4055 u12 12) u76 76),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1330,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1330,Z1330⟩,⟨(R Z2186 u98 98),Z6718,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z2869,Z7680,Z2869,Z2869⟩⟩,⟨⟨(R Z509 u76 76),Z4314,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1494 93),(R (R Z5289 u60 60) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6870,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z906 u20 20),Z4599,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1774,(R Z5744 u60 60),Z1774,Z1774⟩,⟨(R u113 Z2515 113),Z7207,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3451⟩,⟨⟨Z1138,(R (R Z4957 u12 12) u76 76),Z1138,Z1138⟩,⟨Z1965,Z6258,Z1965,Z1965⟩,⟨(R u49 Z2682 49),Z7520,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1183,(R (R Z4979 u12 12) u76 76),Z1183,Z1183⟩,⟨(R u8 Z2037 8),Z6426,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2769,Z7553,Z2769,Z2769⟩⟩,⟨⟨Z298,(R (R Z4096 u12 12) u76 76),Z298,Z298⟩,⟨Z1369,Z5092,Z1369,Z1369⟩,⟨Z2225,Z6793,Z2225,Z2225⟩,⟨(R u113 Z2939 113),(R Z7744 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4395,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1534 93),Z5466,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2382,Z6950,Z2382,Z2382⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u84 Z1019 84),Z4687,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1828,Z5954,Z1828,Z1828⟩,⟨(R u113 Z2557 113),Z7311,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u8 Z1217 8),(R (R Z4998 u12 12) u76 76),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R (R Z2078 u72 72) u103 103),Z6514,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2786,(R Z7595 u98 98),Z2786,Z2786⟩⟩,⟨⟨(R u8 (R u7 Z363 7) 8),Z4152,(R u8 (R u7 Z363 7) 8),(R u8 (R u7 Z363 7) 8)⟩,⟨Z1413,(R Z5167 u103 103),Z1413,Z1413⟩,⟨(R Z2263 u60 60),Z6821,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z2985,Z7782,Z2985,Z2985⟩⟩,⟨⟨Z715,(R Z4483 u103 103),Z715,Z715⟩,⟨(R u93 Z1593 93),(R Z5560 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2452 64),Z6974,(R u64 Z2452 64),(R u64 Z2452 64)⟩,(R u64 Z3280 64)⟩,⟨⟨(R u84 Z1035 84),(R (R Z4910 u12 12) u76 76),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1854,Z6018,Z1854,Z1854⟩,⟨(R u113 Z2605 113),Z7364,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R (R Z5017 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,Z6610,Z2152,Z2152⟩,⟨(R u64 Z2848 64),(R Z7649 u98 98),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z459,Z4215,Z459,Z459⟩,⟨(R u29 Z1470 29),Z5245,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2307 45),Z6850,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4543 u60 60),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5643,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2497 49),Z7016,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3359⟩,⟨⟨Z1107,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1107,Z1107⟩,⟨Z1924,Z6086,Z1924,Z1924⟩,⟨(R u84 Z2663 84),Z7504,(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4066 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1343,(R (R Z5037 u12 12) u76 76),Z1343,Z1343⟩,⟨Z2197,Z6723,Z2197,Z2197⟩,⟨Z2876,(R Z7691 u98 98),Z2876,Z2876⟩⟩,⟨⟨Z525,Z4332,Z525,Z525⟩,⟨(R u29 Z1501 29),(R Z5304 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2332 45),Z6878,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3080⟩,⟨⟨(R u84 Z921 84),(R Z4611 u60 60),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1811,(R Z5762 u103 103),Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z7227,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3456⟩,⟨⟨Z1144,(R (R Z4961 u12 12) u76 76),Z1144,Z1144⟩,⟨(R Z1973 u98 98),Z6286,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2720 113),(R Z7525 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3719,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1154 7),(R (R Z4967 u12 12) u76 76),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u7 Z1984 7),Z6370,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2748,Z7536,Z2748,Z2748⟩⟩,⟨⟨(R u8 Z262 8),(R (R Z4078 u12 12) u76 76),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1352,(R (R Z5043 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2210,Z6750,Z2210,Z2210⟩,⟨(R Z2888 u128 128),Z7712,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z537 u12 12),Z4343,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1507 29),Z5422,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2338 45),Z6908,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3088⟩,⟨⟨Z936,(R (R Z4639 u60 60) u103 103),Z936,Z936⟩,⟨(R Z1817 u103 103),(R Z5811 u60 60),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2526 49),(R Z7250 u98 98),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1199 u71 71),(R (R Z4986 u12 12) u76 76),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u8 Z2043 8),Z6458,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2774,Z7571,Z2774,Z2774⟩⟩,⟨⟨(R u8 (R u7 Z306 7) 8),(R (R (R Z4110 u12 12) u60 60) u76 76),(R u8 (R u7 Z306 7) 8),(R u8 (R u7 Z306 7) 8)⟩,⟨Z1395,Z5122,Z1395,Z1395⟩,⟨Z2236,Z6802,Z2236,Z2236⟩,⟨(R Z2969 u60 60),(R Z7751 u98 98),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1555 29),(R Z5482 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2395 45),Z6956,(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R u84 Z1024 84),(R Z4711 u60 60),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1833,Z5981,Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z7325,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3531⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3823,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u84 Z1232 84),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z2083,(R Z6542 u98 98),Z2083,Z2083⟩,⟨(R u127 Z2815 127),Z7602,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z406,Z4175,Z406,Z406⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z5216,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2269,Z6826,Z2269,Z2269⟩,⟨Z2990,Z7797,Z2990,Z2990⟩⟩,⟨⟨(R u80 Z757 80),Z4519,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u64 Z1624 64),(R Z5578 u60 60),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u80 Z2474 80),Z6980,(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3319⟩,⟨⟨(R u84 Z1040 84),(R (R Z4915 u12 12) u76 76),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1865 u98 98),Z6050,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2616 113),Z7490,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1315,(R (R Z5023 u12 12) u76 76),Z1315,Z1315⟩,⟨Z2159,Z6674,Z2159,Z2159⟩,⟨(R u64 Z2855 64),Z7658,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z483 u12 12),Z4234,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1485 93),(R Z5265 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6858,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3029⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4558 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1734,Z5719,Z1734,Z1734⟩,⟨(R u113 Z2507 113),Z7028,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3401⟩,⟨⟨Z1118,(R (R (R Z4934 u12 12) u60 60) u76 76),Z1118,Z1118⟩,⟨Z1943,Z6190,Z1943,Z1943⟩,⟨(R u84 Z2669 84),Z7509,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3726,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1165 7),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨(R u7 Z1996 7),Z6379,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2757,Z7541,Z2757,Z2757⟩⟩,⟨⟨Z290,(R (R Z4086 u12 12) u76 76),Z290,Z290⟩,⟨Z1357,(R (R (R Z5048 u12 12) u60 60) u76 76),Z1357,Z1357⟩,⟨Z2214,Z6755,Z2214,Z2214⟩,⟨Z2893,(R Z7735 u98 98),Z2893,Z2893⟩⟩,⟨⟨(R Z559 u76 76),Z4371,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1527 93),Z5448,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),Z6918,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3098⟩,⟨⟨(R Z960 u20 20),Z4655,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1821,(R (R Z5829 u60 60) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2531 49),Z7259,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u8 Z1204 8),(R (R Z4991 u12 12) u76 76),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u8 Z2049 8),Z6474,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨Z2778,Z7581,Z2778,Z2778⟩⟩,⟨⟨(R u7 Z320 7),(R (R Z4115 u12 12) u76 76),(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1406,(R Z5145 u60 60),Z1406,Z1406⟩,⟨Z2240,(R Z6808 u98 98),Z2240,Z2240⟩,⟨Z2975,Z7770,Z2975,Z2975⟩⟩,⟨⟨(R Z694 u16 16),(R Z4439 u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5534 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z6962,(R u109 Z2412 109),(R u109 Z2412 109)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1028 84),(R Z4722 u60 60),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1837,(R Z5990 u98 98),Z1837,Z1837⟩,⟨(R u49 Z2588 49),Z7336,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3847,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1240 84),(R (R Z5008 u12 12) u76 76),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R u109 Z2121 109),Z6570,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u127 Z2831 127),Z7625,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z429,Z4195,Z429,Z429⟩,⟨Z1446,Z5230,Z1446,Z1446⟩,⟨Z2279,(R Z6840 u98 98),Z2279,Z2279⟩,⟨Z2994,Z7821,Z2994,Z2994⟩⟩,⟨⟨(R u80 Z813 80),Z4531,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u80 Z1646 80),Z5604,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2490 49),(R Z6994 u98 98),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3328⟩,⟨⟨(R u93 Z1070 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1870 u98 98),Z6070,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R Z2649 u60 60),Z7494,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3633⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4050 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1323,(R (R Z5027 u12 12) u76 76),Z1323,Z1323⟩,⟨Z2178,Z6683,Z2178,Z2178⟩,⟨(R u64 Z2860 64),Z7668,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4243 u60 60),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1490 93),(R Z5286 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),Z6864,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3035⟩,⟨⟨Z901,(R Z4579 u60 60),Z901,Z901⟩,⟨Z1765,(R Z5735 u60 60),Z1765,Z1765⟩,⟨(R u113 Z2512 113),Z7204,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3422⟩,⟨⟨Z1133,(R (R Z4954 u12 12) u76 76),Z1133,Z1133⟩,⟨Z1953,Z6242,Z1953,Z1953⟩,⟨(R u84 Z2673 84),Z7514,(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1178,(R (R Z4975 u12 12) u76 76),Z1178,Z1178⟩,⟨Z2033,(R Z6410 u98 98),Z2033,Z2033⟩,⟨Z2763,Z7546,Z2763,Z2763⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1364,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1364,Z1364⟩,⟨Z2220,Z6767,Z2220,Z2220⟩,⟨(R u113 Z2928 113),(R Z7741 u98 98),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z563 u76 76),Z4383,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1531 93),(R Z5461 u60 60),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),Z6946,(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u84 Z1016 84),Z4675,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1825,(R Z5866 u60 60),Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z7308,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u8 Z1211 8),(R (R Z4995 u12 12) u76 76),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2068,(R Z6494 u98 98),Z2068,Z2068⟩,⟨Z2782,(R Z7591 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R u8 (R u7 Z357 7) 8),Z4135,(R u8 (R u7 Z357 7) 8),(R u8 (R u7 Z357 7) 8)⟩,⟨Z1410,Z5160,Z1410,Z1410⟩,⟨Z2244,Z6815,Z2244,Z2244⟩,⟨Z2982,Z7776,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z709 80),Z4471,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1590 93),Z5545,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z6971,Z2435,Z2435⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u84 Z1032 84),(R (R Z4907 u12 12) u76 76),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1851,Z6006,Z1851,Z1851⟩,⟨(R u113 Z2602 113),(R Z7355 u98 98),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3855,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u29 Z1255 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2145,Z6582,Z2145,Z2145⟩,⟨Z2844,(R Z7646 u98 98),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),Z4207,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1454 84),(R Z5239 u103 103),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2292 u76 76),(R Z6845 u98 98),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2999,Z7846,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4539,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5627 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2494 49),Z7003,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3352⟩,⟨⟨(R u93 Z1083 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),Z6079,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2653 u20 20) u60 60),Z7501,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3642⟩⟩,⟨⟨⟨Z194,(R (R Z4056 u12 12) u76 76),Z194,Z194⟩,⟨Z1335,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1335,Z1335⟩,⟨(R Z2187 u98 98),Z6719,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z2870,(R Z7688 u98 98),Z2870,Z2870⟩⟩,⟨⟨Z510,Z4316,Z510,Z510⟩,⟨(R u93 Z1496 93),Z5292,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,Z6874,Z2329,Z2329⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z907 u20 20),Z4603,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1786,(R Z5747 u60 60),Z1786,Z1786⟩,⟨(R u113 Z2516 113),Z7208,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3452⟩,⟨⟨Z1140,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1140,Z1140⟩,⟨Z1966,Z6266,Z1966,Z1966⟩,⟨(R u113 Z2708 113),(R Z7522 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1195 u71 71),(R (R Z4982 u12 12) u76 76),(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2038,Z6430,Z2038,Z2038⟩,⟨Z2770,Z7554,Z2770,Z2770⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4099 u12 12) u76 76),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1370,Z5093,Z1370,Z1370⟩,⟨Z2229,Z6794,Z2229,Z2229⟩,⟨(R Z2942 u125 125),(R Z7745 u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4399,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1535 93),Z5474,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2383 45),Z6951,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3158⟩,⟨⟨(R u84 Z1020 84),(R Z4698 u60 60),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1829,Z5962,Z1829,Z1829⟩,⟨(R Z2574 u98 98),Z7312,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z4999 u12 12) u60 60) u76 76),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R (R Z2079 u72 72) u103 103),Z6522,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2787,Z7597,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z365 8),Z4156,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1414,Z5176,Z1414,Z1414⟩,⟨(R (R Z2265 u12 12) u60 60),Z6822,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨Z2986,Z7783,Z2986,Z2986⟩⟩,⟨⟨Z722,Z4487,Z722,Z722⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5561 u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R Z2457 u16 16),Z6975,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u64 Z3284 64)⟩,⟨⟨(R u84 Z1036 84),(R (R Z4911 u12 12) u76 76),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1861,Z6022,Z1861,Z1861⟩,⟨(R u113 Z2612 113),Z7377,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1292 93),(R (R (R Z5018 u12 12) u60 60) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2154,Z6614,Z2154,Z2154⟩,⟨(R u64 Z2849 64),(R Z7650 u98 98),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z465,Z4219,Z465,Z465⟩,⟨(R u29 Z1473 29),Z5252,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z6851,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4544 u60 60),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5647 u60 60),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2500 49),Z7017,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3384⟩,⟨⟨Z1108,(R (R Z4930 u12 12) u76 76),Z1108,Z1108⟩,⟨Z1936,Z6090,Z1936,Z1936⟩,⟨(R u84 Z2664 84),Z7505,(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4067 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1345,(R (R Z5038 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2198,Z6724,Z2198,Z2198⟩,⟨Z2878,Z7697,Z2878,Z2878⟩⟩,⟨⟨Z531,Z4334,Z531,Z531⟩,⟨(R u29 Z1502 29),(R Z5307 u60 60),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2333 45),Z6903,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3081⟩,⟨⟨(R u84 Z922 84),(R Z4623 u103 103),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R Z1812 u103 103),Z5770,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,(R Z7228 u98 98),Z2522,Z2522⟩,Z3458⟩,⟨⟨Z1145,(R (R Z4962 u12 12) u76 76),Z1145,Z1145⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R u113 Z2726 113),(R Z7529 u98 98),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3721,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1155,(R (R Z4968 u12 12) u76 76),Z1155,Z1155⟩,⟨(R u7 Z1987 7),Z6371,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2749,Z7537,Z2749,Z2749⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4079 u12 12) u76 76),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1353,(R (R (R Z5044 u12 12) u60 60) u76 76),Z1353,Z1353⟩,⟨Z2211,Z6751,Z2211,Z2211⟩,⟨(R Z2890 u128 128),Z7725,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z550,Z4355,Z550,Z550⟩,⟨(R u29 Z1508 29),Z5427,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2339 45),Z6910,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3092⟩,⟨⟨Z954,(R Z4642 u103 103),Z954,Z954⟩,⟨Z1818,(R Z5817 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2528 49),(R Z7251 u98 98),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3760,Z35,Z35⟩,⟨(R Z1200 u71 71),(R (R Z4987 u12 12) u76 76),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2044,Z6462,Z2044,Z2044⟩,⟨Z2775,Z7573,Z2775,Z2775⟩⟩,⟨⟨(R u8 (R u7 Z308 7) 8),(R (R (R Z4111 u12 12) u60 60) u76 76),(R u8 (R u7 Z308 7) 8),(R u8 (R u7 Z308 7) 8)⟩,⟨Z1396,Z5132,Z1396,Z1396⟩,⟨Z2237,Z6803,Z2237,Z2237⟩,⟨(R Z2970 u60 60),(R Z7754 u98 98),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4422,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1556 29),(R Z5491 u60 60),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2397 45),Z6957,(R u45 Z2397 45),(R u45 Z2397 45)⟩,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R u84 Z1025 84),(R Z4712 u60 60),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1834,Z5982,Z1834,Z1834⟩,⟨(R u49 Z2579 49),(R Z7333 u98 98),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3533⟩⟩,⟨⟨⟨Z88,Z3829,Z88,Z88⟩,⟨(R u84 Z1234 84),(R (R Z5005 u12 12) u76 76),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u45 Z2084 45),(R Z6546 u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u127 Z2818 127),Z7612,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4178 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,(R Z5219 u60 60),Z1440,Z1440⟩,⟨Z2271,Z6827,Z2271,Z2271⟩,⟨Z2991,Z7800,Z2991,Z2991⟩⟩,⟨⟨(R Z776 u71 71),(R Z4522 u103 103),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1627 u16 16),(R Z5581 u60 60),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u80 Z2476 80),Z6983,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3320⟩,⟨⟨(R u84 Z1041 84),(R (R Z4916 u12 12) u76 76),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R Z1866 u98 98),Z6054,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u113 Z2617 113),(R Z7491 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3881,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1319,(R (R Z5024 u12 12) u76 76),Z1319,Z1319⟩,⟨Z2161,Z6678,Z2161,Z2161⟩,⟨(R u64 Z2857 64),Z7660,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z495,Z4235,Z495,Z495⟩,⟨(R u93 Z1486 93),(R Z5269 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6859,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u127 Z3030 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4559 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1735,(R Z5722 u60 60),Z1735,Z1735⟩,⟨(R u113 Z2508 113),Z7029,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3412⟩,⟨⟨Z1119,(R (R Z4935 u12 12) u76 76),Z1119,Z1119⟩,⟨Z1945,Z6210,Z1945,Z1945⟩,⟨(R u84 Z2670 84),Z7510,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3729,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1167 7),(R (R Z4972 u12 12) u76 76),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1998,Z6382,Z1998,Z1998⟩,⟨Z2758,Z7542,Z2758,Z2758⟩⟩,⟨⟨Z292,(R (R Z4087 u12 12) u76 76),Z292,Z292⟩,⟨Z1358,(R (R Z5049 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2215,Z6756,Z2215,Z2215⟩,⟨(R u49 Z2895 49),(R Z7736 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z560 u76 76),Z4374,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1528 93),Z5454,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),Z6919,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z962,Z4659,Z962,Z962⟩,⟨Z1822,(R (R Z5832 u60 60) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2532 49),Z7272,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1205,(R (R Z4992 u12 12) u76 76),Z1205,Z1205⟩,⟨(R u8 Z2050 8),Z6478,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨Z2779,(R Z7588 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u7 Z326 7),Z4123,(R u7 Z326 7),(R u7 Z326 7)⟩,⟨Z1407,Z5150,Z1407,Z1407⟩,⟨Z2241,Z6810,Z2241,Z2241⟩,⟨Z2976,Z7771,Z2976,Z2976⟩⟩,⟨⟨(R Z695 u16 16),Z4443,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1581 93),Z5538,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6964,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1029 84),(R Z4723 u60 60),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1838,Z5994,Z1838,Z1838⟩,⟨(R u49 Z2589 49),Z7341,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3850,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1242,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1242,Z1242⟩,⟨(R u109 Z2122 109),Z6574,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2836 u103 103),(R Z7643 u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),Z4196,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1448 84),Z5231,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2280,(R Z6841 u98 98),Z2280,Z2280⟩,⟨Z2995,Z7825,Z2995,Z2995⟩⟩,⟨⟨(R u80 Z819 80),Z4534,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u80 Z1649 80),(R Z5605 u60 60),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2491 49),(R Z6995 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3333⟩,⟨⟨(R u93 Z1076 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R (R Z2650 u20 20) u60 60),Z7495,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z4051 u12 12) u76 76),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1324,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1324,Z1324⟩,⟨(R Z2183 u98 98),Z6714,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2863,Z7670,Z2863,Z2863⟩⟩,⟨⟨(R Z507 u76 76),Z4246,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1491 93),(R Z5287 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2324 109),Z6866,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u127 Z3037 127)⟩,⟨⟨(R Z904 u20 20),(R Z4591 u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1770,Z5739,Z1770,Z1770⟩,⟨(R u113 Z2513 113),(R Z7205 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3427⟩,⟨⟨Z1135,(R (R Z4955 u12 12) u76 76),Z1135,Z1135⟩,⟨Z1954,Z6246,Z1954,Z1954⟩,⟨(R u84 Z2674 84),Z7515,(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1179,(R (R (R Z4976 u12 12) u60 60) u76 76),Z1179,Z1179⟩,⟨(R u8 Z2034 8),Z6418,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2764,Z7550,Z2764,Z2764⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4094 u12 12) u76 76),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1367,Z5067,Z1367,Z1367⟩,⟨Z2223,Z6771,Z2223,Z2223⟩,⟨(R u113 Z2933 113),(R Z7742 u98 98),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z564,Z4388,Z564,Z564⟩,⟨(R u93 Z1532 93),Z5464,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2363 109),Z6947,(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u84 Z1017 84),Z4679,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1826,(R Z5869 u60 60),Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z7309,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u8 Z1215 8),(R (R Z4996 u12 12) u76 76),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2070,Z6506,Z2070,Z2070⟩,⟨Z2783,(R Z7592 u98 98),Z2783,Z2783⟩⟩,⟨⟨(R u8 (R u7 Z359 7) 8),Z4136,(R u8 (R u7 Z359 7) 8),(R u8 (R u7 Z359 7) 8)⟩,⟨Z1411,(R Z5165 u103 103),Z1411,Z1411⟩,⟨Z2247,(R Z6819 u98 98),Z2247,Z2247⟩,⟨Z2983,Z7777,Z2983,Z2983⟩⟩,⟨⟨(R u80 Z711 80),Z4476,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1591 93),(R Z5548 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,(R Z6972 u98 98),Z2440,Z2440⟩,(R u64 Z3278 64)⟩,⟨⟨(R u84 Z1033 84),(R (R Z4908 u12 12) u76 76),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1852,Z6010,Z1852,Z1852⟩,⟨(R u113 Z2603 113),(R Z7356 u98 98),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3856,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R (R Z5015 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,Z6586,Z2150,Z2150⟩,⟨(R u64 Z2845 64),(R Z7647 u98 98),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4210,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1457 84),Z5241,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2294 u76 76),Z6848,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3015⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4540,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5628 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2495 49),Z7004,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3355⟩,⟨⟨Z1091,(R (R Z4927 u12 12) u76 76),Z1091,Z1091⟩,⟨(R u109 Z1906 109),Z6081,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7502 u98 98),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4062 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1336,(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),Z1336,Z1336⟩,⟨(R Z2188 u98 98),(R Z6721 u98 98),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2872,(R Z7689 u98 98),Z2872,Z2872⟩⟩,⟨⟨(R Z511 u76 76),Z4319,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5295 u60 60),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2330 45),Z6875,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u127 Z3044 127)⟩,⟨⟨Z908,Z4604,Z908,Z908⟩,⟨Z1788,(R Z5750 u60 60),Z1788,Z1788⟩,⟨(R u113 Z2517 113),Z7209,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3454⟩,⟨⟨Z1142,(R (R Z4959 u12 12) u76 76),Z1142,Z1142⟩,⟨(R Z1971 u98 98),Z6274,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2713 113),(R Z7523 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1196,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1196,Z1196⟩,⟨(R u8 Z2039 8),Z6434,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2771,Z7559,Z2771,Z2771⟩⟩,⟨⟨(R u8 (R u7 Z302 7) 8),(R (R Z4103 u12 12) u76 76),(R u8 (R u7 Z302 7) 8),(R u8 (R u7 Z302 7) 8)⟩,⟨Z1380,Z5096,Z1380,Z1380⟩,⟨Z2231,Z6797,Z2231,Z2231⟩,⟨Z2946,(R Z7746 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4407,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1536 93),Z5475,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2384 45),Z6952,(R u45 Z2384 45),(R u45 Z2384 45)⟩,(R u64 Z3169 64)⟩,⟨⟨(R u84 Z1021 84),(R Z4699 u60 60),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1830,Z5966,Z1830,Z1830⟩,⟨Z2575,Z7314,Z2575,Z2575⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1223 u20 20),(R (R Z5000 u12 12) u76 76),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R Z2080 u72 72) u103 103),Z6526,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2797,Z7598,Z2797,Z2797⟩⟩,⟨⟨(R u8 Z366 8),(R Z4159 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5183,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6823,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2987,Z7784,Z2987,Z2987⟩⟩,⟨⟨Z724,Z4491,Z724,Z724⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5562 u103 103),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨Z2466,Z6976,Z2466,Z2466⟩,(R u64 (R (R Z3286 u60 60) u63 63) 64)⟩,⟨⟨(R u84 Z1037 84),(R (R Z4912 u12 12) u76 76),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1862,Z6034,Z1862,Z1862⟩,⟨(R u113 Z2613 113),Z7386,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1293 93),(R (R Z5019 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2156,Z6630,Z2156,Z2156⟩,⟨Z2850,Z7652,Z2850,Z2850⟩⟩,⟨⟨Z469,(R Z4223 u103 103),Z469,Z469⟩,⟨(R u29 Z1474 29),Z5256,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z6853,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4546,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5681 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2502 49),Z7022,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3385⟩,⟨⟨Z1111,(R (R Z4931 u12 12) u76 76),Z1111,Z1111⟩,⟨Z1937,Z6170,Z1937,Z1937⟩,⟨Z2665,Z7506,Z2665,Z2665⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4070 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1347,(R (R (R Z5039 u12 12) u60 60) u76 76),Z1347,Z1347⟩,⟨Z2199,Z6725,Z2199,Z2199⟩,⟨Z2879,Z7698,Z2879,Z2879⟩⟩,⟨⟨(R Z533 u12 12),Z4336,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1503 29),(R Z5310 u60 60),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2334 45),Z6904,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3082⟩,⟨⟨(R u84 Z923 84),(R Z4627 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R Z1813 u103 103),(R Z5786 u60 60),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),Z7230,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3460⟩,⟨⟨Z1146,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1146,Z1146⟩,⟨(R Z1975 u98 98),Z6354,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2731 u125 125),Z7531,(R Z2731 u125 125),(R Z2731 u125 125)⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1158 7),(R (R Z4969 u12 12) u76 76),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R u7 Z1990 7),Z6377,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2750,Z7539,Z2750,Z2750⟩⟩,⟨⟨Z267,(R (R Z4082 u12 12) u76 76),Z267,Z267⟩,⟨Z1354,(R (R Z5045 u12 12) u76 76),Z1354,Z1354⟩,⟨Z2212,Z6752,Z2212,Z2212⟩,⟨(R Z2891 u128 128),(R Z7733 u98 98),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z551,Z4356,Z551,Z551⟩,⟨(R u29 Z1509 29),Z5434,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2356 109),Z6911,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3093⟩,⟨⟨(R Z957 u20 20),(R Z4643 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1819,(R (R Z5825 u60 60) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z7257,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1201,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1201,Z1201⟩,⟨(R u8 Z2045 8),Z6466,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2776,(R Z7578 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R u8 (R u7 Z309 7) 8),(R (R (R Z4112 u12 12) u60 60) u76 76),(R u8 (R u7 Z309 7) 8),(R u8 (R u7 Z309 7) 8)⟩,⟨Z1402,Z5133,Z1402,Z1402⟩,⟨Z2238,Z6806,Z2238,Z2238⟩,⟨(R Z2972 u60 60),(R Z7761 u98 98),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z671,Z4423,Z671,Z671⟩,⟨(R u29 Z1564 29),(R Z5503 u60 60),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2409 109),Z6959,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u84 Z1026 84),Z4714,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1835,Z5983,Z1835,Z1835⟩,⟨(R u49 Z2586 49),Z7334,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1236,(R (R Z5006 u12 12) u76 76),Z1236,Z1236⟩,⟨(R u109 Z2110 109),(R Z6550 u98 98),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u127 Z2822 127),Z7615,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4179 u60 60),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u84 Z1441 84),Z5224,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2273,Z6830,Z2273,Z2273⟩,⟨Z2992,Z7810,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z806 80),(R Z4523 u103 103),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1640 80),(R Z5584 u60 60),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2479 80),Z6987,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3324⟩,⟨⟨(R u29 Z1044 29),(R (R Z4917 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1867 u98 98),(R Z6062 u98 98),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2628,Z7492,Z2628,Z2628⟩,Z3620⟩⟩,⟨⟨⟨Z141,Z3887,Z141,Z141⟩,⟨Z1321,(R (R Z5025 u12 12) u76 76),Z1321,Z1321⟩,⟨Z2172,Z6681,Z2172,Z2172⟩,⟨(R u64 Z2858 64),Z7664,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z504,Z4239,Z504,Z504⟩,⟨(R u93 Z1487 93),Z5278,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6860,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u127 Z3031 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1736,(R Z5726 u103 103),Z1736,Z1736⟩,⟨(R u113 Z2510 113),Z7202,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3413⟩,⟨⟨Z1121,(R (R Z4952 u12 12) u76 76),Z1121,Z1121⟩,⟨Z1946,Z6214,Z1946,Z1946⟩,⟨Z2671,(R Z7512 u98 98),Z2671,Z2671⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3730,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1170,(R (R Z4973 u12 12) u76 76),Z1170,Z1170⟩,⟨Z2030,Z6402,Z2030,Z2030⟩,⟨Z2760,Z7543,Z2760,Z2760⟩⟩,⟨⟨Z293,(R (R (R Z4090 u12 12) u76 76) u103 103),Z293,Z293⟩,⟨Z1359,(R (R (R Z5051 u12 12) u60 60) u76 76),Z1359,Z1359⟩,⟨Z2217,Z6759,Z2217,Z2217⟩,⟨(R u113 Z2921 113),(R Z7738 u98 98),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z561 u76 76),Z4379,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1529 93),Z5458,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2360 109),Z6920,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u84 Z967 84),(R Z4663 u60 60),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1823,(R (R Z5835 u60 60) u103 103),Z1823,Z1823⟩,⟨(R u113 Z2549 113),Z7285,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u8 Z1209 8),(R (R Z4993 u12 12) u76 76),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2051,Z6482,Z2051,Z2051⟩,⟨Z2780,(R Z7589 u98 98),Z2780,Z2780⟩⟩,⟨⟨(R u8 (R u7 Z354 7) 8),Z4130,(R u8 (R u7 Z354 7) 8),(R u8 (R u7 Z354 7) 8)⟩,⟨Z1408,Z5158,Z1408,Z1408⟩,⟨Z2242,Z6811,Z2242,Z2242⟩,⟨Z2978,Z7772,Z2978,Z2978⟩⟩,⟨⟨Z696,Z4447,Z696,Z696⟩,⟨(R u93 Z1582 93),(R Z5539 u60 60),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2421 109),Z6965,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u84 Z1030 84),(R (R Z4904 u12 12) u76 76),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1849,Z5998,Z1849,Z1849⟩,⟨(R u49 Z2590 49),(R Z7353 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3852,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1245 84),(R (R Z5010 u12 12) u76 76),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2133,Z6578,Z2133,Z2133⟩,⟨Z2840,(R Z7644 u98 98),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z440 65),Z4199,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u84 Z1450 84),(R Z5232 u60 60),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2282,(R Z6842 u98 98),Z2282,Z2282⟩,⟨Z2996,Z7835,Z2996,Z2996⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4535,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1654 u128 128),Z5620,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2492 49),(R Z6996 u98 98),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨(R u93 Z1077 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1873 45),Z6077,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2651 u20 20),Z7496,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3639⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4054 u12 12) u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1327,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1327,Z1327⟩,⟨(R Z2184 u98 98),Z6715,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2867,Z7671,Z2867,Z2867⟩⟩,⟨⟨(R Z508 u76 76),Z4247,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1493 93),(R Z5288 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2326 109),Z6869,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u127 Z3038 127)⟩,⟨⟨(R Z905 u20 20),Z4595,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1773,(R Z5740 u60 60),Z1773,Z1773⟩,⟨(R u113 Z2514 113),Z7206,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3430⟩,⟨⟨Z1137,(R (R Z4956 u12 12) u76 76),Z1137,Z1137⟩,⟨Z1960,Z6250,Z1960,Z1960⟩,⟨Z2675,Z7516,Z2675,Z2675⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1181,(R (R Z4977 u12 12) u76 76),Z1181,Z1181⟩,⟨Z2035,Z6422,Z2035,Z2035⟩,⟨Z2768,Z7552,Z2768,Z2768⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4095 u12 12) u76 76),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,(R Z5070 u60 60),Z1368,Z1368⟩,⟨Z2224,Z6774,Z2224,Z2224⟩,⟨(R u113 Z2934 113),(R Z7743 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R Z4391 u103 103),Z618,Z618⟩,⟨(R u93 Z1533 93),(R Z5465 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),(R Z6949 u98 98),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u84 Z1018 84),(R Z4683 u60 60),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1827,Z5907,Z1827,Z1827⟩,⟨(R u113 Z2555 113),(R Z7310 u98 98),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1216,(R (R Z4997 u12 12) u76 76),Z1216,Z1216⟩,⟨Z2073,Z6510,Z2073,Z2073⟩,⟨Z2784,(R Z7594 u98 98),Z2784,Z2784⟩⟩,⟨⟨(R u8 (R u7 Z360 7) 8),Z4147,(R u8 (R u7 Z360 7) 8),(R u8 (R u7 Z360 7) 8)⟩,⟨Z1412,(R Z5166 u103 103),Z1412,Z1412⟩,⟨Z2253,Z6820,Z2253,Z2253⟩,⟨Z2984,Z7779,Z2984,Z2984⟩⟩,⟨⟨(R u80 Z712 80),Z4479,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5556 u60 60),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2446,Z6973,Z2446,Z2446⟩,(R u64 Z3279 64)⟩,⟨⟨(R u84 Z1034 84),(R (R Z4909 u12 12) u76 76),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1853,Z6014,Z1853,Z1853⟩,⟨(R u113 Z2604 113),Z7363,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R (R Z5016 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨Z2847,(R Z7648 u98 98),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z452 65),Z4211,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1462 u76 76),(R Z5244 u60 60),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2302 45),Z6849,(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4542 u60 60),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5635 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2496 49),Z7011,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3357⟩,⟨⟨Z1095,(R (R Z4928 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z1920 u103 103),Z6082,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2661 84),Z7503,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4065 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1341,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1341,Z1341⟩,⟨Z2189,Z6722,Z2189,Z2189⟩,⟨Z2873,(R Z7690 u98 98),Z2873,Z2873⟩⟩,⟨⟨Z512,Z4327,Z512,Z512⟩,⟨Z1500,(R Z5300 u60 60),Z1500,Z1500⟩,⟨(R u45 Z2331 45),Z6876,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3049⟩,⟨⟨(R u84 Z920 84),Z4607,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1789,Z5754,Z1789,Z1789⟩,⟨(R u113 Z2519 113),Z7213,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3455⟩,⟨⟨Z1143,(R (R Z4960 u12 12) u76 76),Z1143,Z1143⟩,⟨(R Z1972 u98 98),Z6278,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2719 113),(R Z7524 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3756,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1197 u71 71),(R (R Z4984 u12 12) u76 76),(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨(R u8 Z2040 8),Z6450,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨Z2772,(R Z7568 u98 98),Z2772,Z2772⟩⟩,⟨⟨(R u8 (R u7 Z303 7) 8),(R (R Z4106 u12 12) u76 76),(R u8 (R u7 Z303 7) 8),(R u8 (R u7 Z303 7) 8)⟩,⟨Z1383,Z5097,Z1383,Z1383⟩,⟨Z2232,Z6798,Z2232,Z2232⟩,⟨Z2965,(R Z7748 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4411 u60 60),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1552,Z5476,Z1552,Z1552⟩,⟨(R u45 Z2386 45),Z6953,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3183⟩,⟨⟨(R u84 Z1022 84),Z4703,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1831,Z5974,Z1831,Z1831⟩,⟨(R u49 Z2576 49),Z7318,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1228 84),(R (R Z5002 u12 12) u76 76),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z6534 u98 98),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2803,Z7599,Z2803,Z2803⟩⟩,⟨⟨(R u8 Z369 8),Z4167,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5187 u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6824,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2988,Z7785,Z2988,Z2988⟩⟩,⟨⟨(R Z747 u16 16),Z4499,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,(R (R Z5563 u60 60) u103 103),Z1606,Z1606⟩,⟨(R u80 Z2470 80),Z6977,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3317⟩,⟨⟨(R u84 Z1038 84),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1863,Z6038,Z1863,Z1863⟩,⟨(R u113 Z2614 113),Z7390,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1304,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1304,Z1304⟩,⟨Z2157,Z6634,Z2157,Z2157⟩,⟨(R u64 Z2851 64),Z7653,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z478,Z4227,Z478,Z478⟩,⟨(R u29 Z1483 29),(R Z5260 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2314 109),Z6856,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4547,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1723,(R Z5699 u60 60),Z1723,Z1723⟩,⟨(R u49 Z2505 49),Z7023,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3393⟩,⟨⟨Z1114,(R (R Z4932 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1940,Z6182,Z1940,Z1940⟩,⟨Z2666,Z7507,Z2666,Z2666⟩,Z3661⟩⟩,⟨⟨⟨Z247,(R (R Z4074 u12 12) u76 76),Z247,Z247⟩,⟨Z1349,(R (R Z5040 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2206,Z6726,Z2206,Z2206⟩,⟨Z2885,Z7699,Z2885,Z2885⟩⟩,⟨⟨(R Z534 u12 12),(R Z4338 u103 103),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1505 29),Z5420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2336 45),Z6905,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3086⟩,⟨⟨(R u84 Z924 84),(R Z4631 u103 103),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R Z1814 u103 103),(R Z5791 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),(R Z7248 u98 98),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3462⟩,⟨⟨Z1147,(R (R Z4964 u12 12) u76 76),Z1147,Z1147⟩,⟨(R Z1976 u98 98),Z6358,(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2734,Z7532,Z2734,Z2734⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24523 ok24523)
