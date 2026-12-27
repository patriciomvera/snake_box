import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024123) (lf 972886381565771846) (lf 57349)) (node (lf 127005875364007) (lf 16912449603) (lf 9002839852772854530070) (lf 127005875364007)) (node (lf 4362592303) (lf 1080980466318344208) (lf 4362592303) (lf 4362592303)) (node (lf 778333) (lf 918833285265195060) (lf 778333) (lf 778333))) (node (node (lf 4899086345) (lf 3457297) (lf 7231862342004387381256) (lf 4899086345)) (node (lf 8707655931444491223180) (lf 1080958479508570156) (lf 7969786164642314584102) (lf 8707655931444491223180)) (node (lf 118210990497927) (lf 112162266251316) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305049) (lf 1135039055815114830) (lf 15101305049) (lf 15101305049))) (node (node (lf 9346855575561) (lf 3342663) (lf 6125057699778824273932) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 1144024264971190339) (lf 7969885260326791331908) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 8264852999531353325596) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 1130493675953225742) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 963870385950048390) (lf 94568939094032) (lf 828740402130911246) (lf 963870385950048390)) (node (lf 1515577) (lf 17046683664) (lf 1515577) (lf 1515577)) (node (lf 102762974726246480931749908) (lf 9298239963929923944478) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16175145137) (lf 828753594659684379) (lf 16175145137) (lf 16175145137)))) (node (node (node (lf 1597579) (lf 9335178535360133824700) (lf 135250333057104) (lf 1597579)) (node (lf 7046750217) (lf 918841536836894748) (lf 8707610890496253411364) (lf 7046750217)) (node (lf 12819226783) (lf 116558702215196) (lf 12819226783) (lf 12819226783)) (node (lf 1728715) (lf 8855337980866691924032) (lf 1728715) (lf 1728715))) (node (node (lf 13624500363) (lf 3490079) (lf 6789194527430081380360) (lf 13624500363)) (node (lf 105015240155303) (lf 1008913530592428078) (lf 1062940778772955174) (lf 105015240155303)) (node (lf 57730333745223) (lf 139650191573046) (lf 57730333745223) (lf 57730333745223)) (node (lf 1990891) (lf 1130481580922486792) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3424597) (lf 792710505600253964) (lf 3422724115)) (node (lf 134702591025331) (lf 116553870327875) (lf 1107994367903793222) (lf 134702591025331)) (node (lf 12322848423588720623686) (lf 9371810766343270563868) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 68726792233005) (lf 747682760227078164) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537312397) (lf 117653516083216) (lf 9076842997451894620174) (lf 10537312397)) (node (lf 12886417588) (lf 864785690750451728) (lf 12886417588) (lf 12886417588)) (node (lf 8117540287063797563540) (lf 7527172396562072010796) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576213) (lf 1130537658029604902) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 13221568645) (lf 1024113) (lf 6051162634893771505672) (lf 13221568645)) (node (lf 11611234443) (lf 878296495940796446) (lf 8560118002699601379364) (lf 11611234443)) (node (lf 680003) (lf 123155906297886) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 9298167925027583557696) (lf 8389369885) (lf 8389369885))) (node (node (lf 95118293049477) (lf 3506479) (lf 7305793433487435923464) (lf 95118293049477)) (node (lf 4362477615) (lf 1080963973643788342) (lf 8560172052492199690288) (lf 4362477615)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638241477) (lf 972862740790706184) (lf 15638241477) (lf 15638241477))) (node (node (lf 10182981046450943836164) (lf 3408225) (lf 6051207674188580175886) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 1080981565829988419) (lf 9076897092324469669996) (lf 9002857885867424645268)) (node (lf 62127843418185) (lf 7527046288075924013086) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104127590573) (lf 828747553654112278) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14966579343) (lf 11544059948) (lf 7305739396888977145876) (lf 14966579343)) (node (lf 1564843) (lf 918833285130780688) (lf 1564843) (lf 1564843)) (node (lf 122610110881991) (lf 9372080991117006307372) (lf 122610110881991) (lf 122610110881991)) (node (lf 140204310421719) (lf 1062946279485440048) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 8559928836122088685576) (lf 4764917767)) (node (lf 97318390292645) (lf 1144001175226966046) (lf 972867685371740196) (lf 97318390292645)) (node (lf 117111747289221) (lf 139649520484396) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523604055) (lf 963882476215320652) (lf 8523604055) (lf 8523604055))) (node (node (lf 25840603750411) (lf 3440961) (lf 8560262102494514708488) (lf 25840603750411)) (node (lf 132503030849709) (lf 1135012670153392192) (lf 882806687403638840) (lf 132503030849709)) (node (lf 7181295691) (lf 123159530176596) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375))) (node (node (lf 47832446984211) (lf 3416479) (lf 8707601871202370748430) (lf 47832446984211)) (node (lf 135802505339063) (lf 1144052852273938499) (lf 135802505339063) (lf 135802505339063)) (node (lf 14430150867) (lf 864777995108745246) (lf 14430150867) (lf 14430150867)) (node (lf 131957100691630) (lf 891802894427799588) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 1400995) (lf 13690830915) (lf 8560027923010472411158) (lf 1400995)) (node (lf 8389107765) (lf 1135012667535654928) (lf 8389107765) (lf 8389107765)) (node (lf 5973401685) (lf 8265060175009817395246) (lf 5973401685) (lf 5973401685)) (node (lf 974953) (lf 1130537659237564472) (lf 974953) (lf 974953))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2089211) (lf 1062958374113345606) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 17047249022) (lf 972859988790345750) (lf 1035923583015338118)) (node (lf 4228309023) (lf 1135039055815114768) (lf 4228309023) (lf 4228309023)) (node (lf 778323) (lf 8855446060660679245876) (lf 778323) (lf 778323))) (node (node (lf 109960357789828) (lf 3162391) (lf 8560027915313891016712) (lf 109960357789828)) (node (lf 1433647) (lf 1144008874291871788) (lf 7305739406784581795878) (lf 1433647)) (node (lf 963880284776317062) (lf 131953475846196) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 827427) (lf 9298167936022699835476) (lf 827427) (lf 827427))) (node (node (lf 44531361898505) (lf 3440973) (lf 7305649320498383061004) (lf 44531361898505)) (node (lf 29140480991253) (lf 112163272900684) (lf 972885277557784644) (lf 29140480991253)) (node (lf 121509793800333) (lf 7527046286976412385308) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957033582792) (lf 828747553117241358) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1286299) (lf 107214061027344) (lf 9002839848374808018958) (lf 1286299)) (node (lf 4362543159) (lf 918820090991050768) (lf 4362543159) (lf 4362543159)) (node (lf 134704470319301) (lf 7379481350381815316524) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577896691) (lf 1130511269750145062) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1089541) (lf 17114783935) (lf 1062968269717995608) (lf 1089541)) (node (lf 3825508361) (lf 963856087936163868) (lf 7231916400593078714404) (lf 3825508361)) (node (lf 4362543153) (lf 138548935098396) (lf 4362543153) (lf 4362543153)) (node (lf 1663131) (lf 8265060184905422045248) (lf 1663131) (lf 1663131))) (node (node (lf 24740957888523) (lf 3260711) (lf 7969786148149640167432) (lf 24740957888523)) (node (lf 11879702671) (lf 1135002771931029550) (lf 9076843010646034153510) (lf 11879702671)) (node (lf 57729796874309) (lf 116561118134336) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990819) (lf 1130493675550572552) (lf 1990819) (lf 1990819))) (node (node (lf 12013707411) (lf 3408215) (lf 7231952416195958210572) (lf 12013707411)) (node (lf 103916265447589) (lf 138546787237955) (lf 9003056051943247773766) (lf 103916265447589)) (node (lf 12322848423588720590862) (lf 9298077833243826683932) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132507057873101) (lf 828747553519894548) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14832345229) (lf 131948912074768) (lf 6493992585651732906004) (lf 14832345229)) (node (lf 1007677) (lf 954857684640038928) (lf 1007677) (lf 1007677)) (node (lf 65426915254343) (lf 8265060173910305767468) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664461493) (lf 1130504673351368752) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 11074183301) (lf 8389533761) (lf 630578719991365640) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 900806791725080606) (lf 882795692287361060) (lf 8633859947400709554314)) (node (lf 1728707) (lf 95669054717996) (lf 1728707) (lf 1728707)) (node (lf 15101304989) (lf 9372081002112122585152) (lf 15101304989) (lf 15101304989))) (node (node (lf 774704907278172292) (lf 3424565) (lf 8707745983091911983112) (lf 774704907278172292)) (node (lf 62126769446959) (lf 918839888039215168) (lf 9076689893756261417008) (lf 62126769446959)) (node (lf 128107668906181) (lf 117661435084876) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906676901) (lf 1062934733338279944) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516339626117) (lf 3309923) (lf 7305586271203111387150) (lf 99516339626117)) (node (lf 65424767508503) (lf 1080987063388209219) (lf 65424767508503) (lf 65424767508503)) (node (lf 62127843418129) (lf 7084333437505344225310) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167084) (lf 1130531059885998102) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15101075615) (lf 11677491246) (lf 891794095449096212) (lf 15101075615)) (node (lf 1466523) (lf 864791188308672528) (lf 1466523) (lf 1466523)) (node (lf 135804250415255) (lf 7896026214343152943150) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310323383) (lf 1130538758212337712) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 11208302727) (lf 3178761) (lf 6789068426640514777096) (lf 11208302727)) (node (lf 130303739125925) (lf 864785697394393132) (lf 1107975676206120996) (lf 130303739125925)) (node (lf 8412634141899923931268) (lf 109962840309806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8523603999) (lf 1144026463994495052) (lf 8523603999) (lf 8523603999))) (node (node (lf 81604190059559036492267526) (lf 3547567) (lf 9076842994153359736840) (lf 81604190059559036492267526)) (node (lf 131953275027628) (lf 1144019866924638272) (lf 7969885253729721565240) (lf 131953275027628)) (node (lf 1053954476615417994) (lf 123159664394326) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1892551) (lf 1130504670935449612) (lf 1892551) (lf 1892551))) (node (node (lf 10256777044238822162438) (lf 3359103) (lf 6789149494732342476814) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 11677319184) (lf 100617327796375) (lf 100617327796375)) (node (lf 14430134419) (lf 9298059819944828796958) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 90168208523300) (lf 1974385) (lf 1974385))) (node (node (lf 99517413499013) (lf 14227767363) (lf 6789149499130388987926) (lf 99517413499013)) (node (lf 12953559221) (lf 112155421147152) (lf 12953559221) (lf 12953559221)) (node (lf 6510288981) (lf 1144009971320078382) (lf 6510288981) (lf 6510288981)) (node (lf 7986815033) (lf 107762542051396) (lf 7986815033) (lf 7986815033))))) (node (node (node (node (lf 1335429) (lf 8389566573) (lf 118757658394704) (lf 1335429)) (node (lf 3825524773) (lf 878296495806578716) (lf 9076861016248450646038) (lf 3825524773)) (node (lf 8523341855) (lf 94568469331996) (lf 8523341855) (lf 8523341855)) (node (lf 1810643) (lf 7896071254737473241142) (lf 1810643) (lf 1810643))) (node (node (lf 1138699) (lf 3440925) (lf 6789149491433807593480) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 900827139535339566) (lf 8707691956389057855526) (lf 91276186993368266130636814)) (node (lf 1646665) (lf 109963377180726) (lf 1646665) (lf 1646665)) (node (lf 1925349) (lf 9372026971011221946454) (lf 1925349) (lf 1925349))) (node (node (lf 44533509398541) (lf 3359055) (lf 8707601870102859120652) (lf 44533509398541)) (node (lf 64325255864341) (lf 1080976071694614604) (lf 8560262135479863541828) (lf 64325255864341)) (node (lf 990904631520952460) (lf 8264925057125391384604) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 15906726059) (lf 1044920335231418382) (lf 15906726059) (lf 15906726059))) (node (node (lf 1286173) (lf 107215269134352) (lf 891790796914212878) (lf 1286173)) (node (lf 4362543157) (lf 864777994168942608) (lf 4362543157) (lf 4362543157)) (node (lf 134704738771141) (lf 9371729710346070769708) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880243) (lf 137999850012710) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 4630585349) (lf 8523849825) (lf 1099005862830047336) (lf 4630585349)) (node (lf 7046897713) (lf 1080949679992627228) (lf 8560081973902582349860) (lf 7046897713)) (node (lf 106115557171377) (lf 98966650126366) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321741) (lf 1008911876090347584) (lf 6510321741) (lf 6510321741))) (node (node (lf 42334217707533) (lf 3244331) (lf 7231952413996934955016) (lf 42334217707533)) (node (lf 12819226791) (lf 918833285130903604) (lf 828759093828583472) (lf 12819226791)) (node (lf 57729259970569) (lf 138551351017536) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852597349) (lf 1130500272620437512) (lf 7852597349) (lf 7852597349))) (node (node (lf 14161436819) (lf 3359067) (lf 8707691942095406694412) (lf 14161436819)) (node (lf 134702591025317) (lf 963886874261880899) (lf 1062968266563715152) (lf 134702591025317)) (node (lf 44535523155985) (lf 1134992876326469660) (lf 44535523155985) (lf 44535523155985)) (node (lf 130307900154029) (lf 1044920335634071572) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551816850382935736334) (lf 139648916504592) (lf 738671708118220820) (lf 10551816850382935736334)) (node (lf 417835) (lf 900815587817930768) (lf 417835) (lf 417835)) (node (lf 103367511432038939215151174) (lf 1135001672419491884) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1135041812513980596) (lf 1130512369932877872) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 1006706695) (lf 794689) (lf 6051171642093026263048) (lf 1006706695)) (node (lf 59926672416781) (lf 107212987547678) (lf 9002893903664964468772) (lf 59926672416781)) (node (lf 97926090784102505085681668) (lf 109962706092076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16980353229) (lf 1008916274136858696) (lf 16980353229) (lf 16980353229))) (node (node (lf 7527046286980775231620) (lf 3424567) (lf 7969885227341442498568) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 107215269249088) (lf 8707836077074692112432) (lf 7583703085)) (node (lf 1044953874296258756) (lf 139651667968076) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9003074085041038983332) (lf 1107970729612066824) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 810733704834072708) (lf 3359091) (lf 6125057700878335901710) (lf 810733704834072708)) (node (lf 93696104730989123407855654) (lf 1144037459110920259) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62128917192721) (lf 9297942726354516951070) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175161519) (lf 792723704772952100) (lf 16175161519) (lf 16175161519))) (node (node (lf 123158188507292) (lf 12215148598) (lf 9076861015148939018260) (lf 123158188507292)) (node (lf 2056347) (lf 1080963973643681808) (lf 2056347) (lf 2056347)) (node (lf 9076798002144061571270) (lf 7822284274044454305838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280365750) (lf 1130512370469748792) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13355835527) (lf 3326217) (lf 6789077433839769534472) (lf 13355835527)) (node (lf 130304007577765) (lf 918841537910636588) (lf 9076770951952484466724) (lf 130304007577765)) (node (lf 47834058006599) (lf 117659421818926) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 9298239989218691383372) (lf 17114587351) (lf 17114587351))) (node (node (lf 96217938911371) (lf 3260741) (lf 6493893502061884063756) (lf 96217938911371)) (node (lf 1466419) (lf 109962102161480) (lf 1044936275599687736) (lf 1466419)) (node (lf 59928820162573) (lf 131956428636256) (lf 59928820162573) (lf 59928820162573)) (node (lf 15503777959) (lf 85221547048972) (lf 15503777959) (lf 15503777959))) (node (node (lf 118209782145171) (lf 3506559) (lf 792711605111881742) (lf 118209782145171)) (node (lf 135802505322663) (lf 13422362640) (lf 135802505322663) (lf 135802505322663)) (node (lf 46734814781461) (lf 1008893184392675358) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194609) (lf 1044925283906158628) (lf 7584194609) (lf 7584194609))) (node (node (lf 1026919682631049378) (lf 15033720928) (lf 7969786155846221561878) (lf 1026919682631049378)) (node (lf 12685058221) (lf 1135019264605519888) (lf 12685058221) (lf 12685058221)) (node (lf 123709622509781) (lf 9298167915131978907694) (lf 123709622509781) (lf 123709622509781)) (node (lf 958521) (lf 1130531062973005892) (lf 958521) (lf 958521))))) (node (node (node (node (lf 1335431) (lf 1139548161054703836) (lf 129752774836304) (lf 1335431)) (node (lf 3288653833) (lf 878307490923020316) (lf 7305658340891777351716) (lf 3288653833)) (node (lf 17114341567) (lf 105563585773596) (lf 17114341567) (lf 17114341567)) (node (lf 1827027) (lf 8855401025763917086774) (lf 1827027) (lf 1827027))) (node (node (lf 11476770955) (lf 3359007) (lf 7969741112153366380552) (lf 11476770955)) (node (lf 11142112669538808283150) (lf 107214061289518) (lf 891803991053746214) (lf 11142112669538808283150)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 9372081028500401651824) (lf 1925351) (lf 1925351))) (node (node (lf 10035389090457605750792) (lf 3211601) (lf 6789149493632830849036) (lf 10035389090457605750792)) (node (lf 93091568007182266614972436) (lf 1135019269370642508) (lf 972886377069412422) (lf 93091568007182266614972436)) (node (lf 1062970472097415308) (lf 864776895597117468) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930667) (lf 1130537656418992142) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10478164980977407000588) (lf 112163272884240) (lf 1044913185855504398) (lf 10478164980977407000588)) (node (lf 105565532897460) (lf 1144001175226662928) (lf 105565532897460) (lf 105565532897460)) (node (lf 121510330671253) (lf 8264961094718503436332) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389566549) (lf 1130531060959739942) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 4630814725) (lf 1040449) (lf 1130537662727225452) (lf 4630814725)) (node (lf 1400875) (lf 1144003926019784732) (lf 7231952429390097743908) (lf 1400875)) (node (lf 869299194305118384) (lf 112160789856286) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8389369941) (lf 9298113881832055013440) (lf 8389369941) (lf 8389369941))) (node (node (lf 81000834017446539126980612) (lf 3506477) (lf 8560117987306438590472) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 1080962874132160564) (lf 9076626843361478115376) (lf 3288719405)) (node (lf 57730333745161) (lf 116561655005256) (lf 57730333745161) (lf 57730333745161)) (node (lf 7852564549) (lf 891797947497889800) (lf 7852564549) (lf 7852564549))) (node (node (lf 46731190509587) (lf 3490139) (lf 1062926485121794060) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 1135023662652096579) (lf 1108015258624950352) (lf 9002857885867424759972)) (node (lf 62128917192783) (lf 8855446047466539712540) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091597) (lf 738675561106538518) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 86441664369572064459407374) (lf 10469531676) (lf 6494001592850987663380) (lf 86441664369572064459407374)) (node (lf 1548459) (lf 1080959575597105168) (lf 1548459) (lf 1548459)) (node (lf 103367511432038939215052822) (lf 9298167914032467279916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 972874284790382640) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1543626759) (lf 3219847) (lf 7231763262812585050120) (lf 1543626759)) (node (lf 90673421184014633310388236) (lf 1080950779504255006) (lf 8560181053094384680996) (lf 90673421184014633310388236)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510338127) (lf 9298113886230101524552) (lf 6510338127) (lf 6510338127))) (node (node (lf 25839664226315) (lf 3506491) (lf 972852292208951304) (lf 25839664226315)) (node (lf 4362477585) (lf 1008911876090257472) (lf 9076843016143592292400) (lf 4362477585)) (node (lf 1044953874296258696) (lf 16107044942) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7986798663) (lf 1130484879725854732) (lf 7986798663) (lf 7986798663))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7305649321597894688782) (lf 7822230220957683957892)) (node (lf 101717107957927) (lf 1135039060579942512) (lf 101717107957927) (lf 101717107957927)) (node (lf 101553901350691461298454544) (lf 8264952079822667284510) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114685615) (lf 882795697320525860) (lf 17114685615) (lf 17114685615))) (node (node (lf 319523) (lf 12885450816) (lf 7231862349700968775702) (lf 319523)) (node (lf 4362575917) (lf 105558351282192) (lf 4362575917) (lf 4362575917)) (node (lf 9076798002144061472918) (lf 9298023799943902789678) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9372058511608756486326) (lf 1044936279022436408) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 7305658333200028598407) (lf 3211535) (lf 8707538817509052563464) (lf 7305658333200028598407)) (node (lf 103915460010125) (lf 1008900880973791267) (lf 9076861023945032040484) (lf 103915460010125)) (node (lf 98530627489893313900199942) (lf 139649654702126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510321745) (lf 1144031961552699470) (lf 6510321745) (lf 6510321745))) (node (node (lf 95667109314694) (lf 3211591) (lf 8559928838321111941132) (lf 95667109314694)) (node (lf 16308936883) (lf 963880277192015939) (lf 9076770962947600744504) (lf 16308936883)) (node (lf 100344827885064449117683724) (lf 139654083887216) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 925801) (lf 1062934733606715404) (lf 925801) (lf 925801))) (node (node (lf 118209782145159) (lf 85766403489808) (lf 9002803819577788989454) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 14362001424) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135043605) (lf 9298113863140357341214) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 1130537657895387172) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1368103) (lf 16107462768) (lf 828744800177422358) (lf 1368103)) (node (lf 16980091053) (lf 131948912164880) (lf 16980091053) (lf 16980091053)) (node (lf 123159866687700) (lf 7822284277342989189172) (lf 123159866687700) (lf 123159866687700)) (node (lf 860217) (lf 1107993268728021060) (lf 860217) (lf 860217)))))) (node (node (node (node (node (lf 90117) (lf 1040507) (lf 1044943975603830854) (lf 90117)) (node (lf 127005875298439) (lf 16913031292) (lf 9076626829067826954262) (lf 127005875298439)) (node (lf 4362592287) (lf 1135023662652096528) (lf 4362592287) (lf 4362592287)) (node (lf 761939) (lf 1008905279020580916) (lf 761939) (lf 761939))) (node (node (lf 9740205138888510980100) (lf 3522833) (lf 7305649318299359805448) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 1080971124496269356) (lf 8560081975002093977638) (lf 8707709976289488486540)) (node (lf 127007083520135) (lf 12080234548) (lf 127007083520135) (lf 127007083520135)) (node (lf 123709958095064) (lf 1144052852273938510) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 26939175854093) (lf 3457353) (lf 6493992581253686394892) (lf 26939175854093)) (node (lf 1482805) (lf 1144024269602144328) (lf 8560181070686570725444) (lf 1482805)) (node (lf 112713566560397) (lf 9297870667660967264284) (lf 112713566560397) (lf 112713566560397)) (node (lf 131957033582820) (lf 747682759824424974) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 963870386419851398) (lf 107213926793232) (lf 7969822180245194080270) (lf 963870386419851398)) (node (lf 35737953558581) (lf 774704900767711248) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311307530437) (lf 9372026940224896368670) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856689) (lf 828753601303609382) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1335443) (lf 2089087) (lf 138005219033168) (lf 1335443)) (node (lf 3825606693) (lf 89620667285532) (lf 9002758795676143108132) (lf 3825606693)) (node (lf 17114325167) (lf 117658213859356) (lf 17114325167) (lf 17114325167)) (node (lf 2056403) (lf 918839882334961728) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 3522847) (lf 7231916385199915925512) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1080959579020197934) (lf 8560262118987189125158) (lf 97318524477583)) (node (lf 48933166964745) (lf 109964048269376) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925315) (lf 698139315229851656) (lf 1925315) (lf 1925315))) (node (node (lf 5570207763) (lf 3473749) (lf 7969786150348663422988) (lf 5570207763)) (node (lf 99517816152213) (lf 117653516173379) (lf 8560262136579375169606) (lf 99517816152213)) (node (lf 100948774286038799349235726) (lf 7527172387765978988572) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630434348) (lf 1130494775867523092) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12684861589) (lf 117660831105040) (lf 9076861011850404134926) (lf 12684861589)) (node (lf 516157) (lf 900814488306286608) (lf 516157) (lf 516157)) (node (lf 9003002018649834406036) (lf 8855337969871575646252) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664576181) (lf 1130538757541249062) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 10000375941) (lf 1024097) (lf 6124949611188743929864) (lf 10000375941)) (node (lf 15772000427) (lf 783715955963707422) (lf 8707691955289546227748) (lf 15772000427)) (node (lf 1614019) (lf 131951999451166) (lf 1614019) (lf 1614019)) (node (lf 15101305045) (lf 9371954901322555981888) (lf 15101305045) (lf 15101305045))) (node (node (lf 112710479093893) (lf 3522863) (lf 882780299124572168) (lf 112710479093893)) (node (lf 3288719377) (lf 1135007172595253302) (lf 891809488611885104) (lf 3288719377)) (node (lf 128107668906183) (lf 139651399532616) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 1130522262853320712) (lf 15638241445) (lf 15638241445))) (node (node (lf 10182981059645083369476) (lf 3473761) (lf 6124994650483552600078) (lf 10182981059645083369476)) (node (lf 1499191) (lf 1080981571400237142) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 8264916051025648255006) (lf 44535388905489) (lf 44535388905489)) (node (lf 130307497500845) (lf 882790749182656534) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 8191210140077751713934) (lf 11543273516) (lf 828743700665794580) (lf 8191210140077751713934)) (node (lf 1564827) (lf 98961281417232) (lf 1564827) (lf 1564827)) (node (lf 122610110881943) (lf 7379508373079091216430) (lf 122610110881943) (lf 122610110881943)) (node (lf 140204310421687) (lf 1130533260654116912) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8707502788712033533960) (lf 4765048839)) (node (lf 97318390292621) (lf 783720904101576748) (lf 1044925280483409956) (lf 97318390292621)) (node (lf 125908377182341) (lf 98967723868206) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376054815) (lf 1008918473160114252) (lf 6376054815) (lf 6376054815))) (node (node (lf 43432789794827) (lf 3473729) (lf 8707836055084459556872) (lf 43432789794827)) (node (lf 132504104607919) (lf 1135012667535679552) (lf 8560172056890246201400) (lf 132504104607919)) (node (lf 5302214667) (lf 131955623329876) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 792718755963994124) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832447049751) (lf 3473789) (lf 9002749776382260445198) (lf 47832447049751)) (node (lf 101717107859607) (lf 10469212176) (lf 101717107859607) (lf 101717107859607)) (node (lf 16309199059) (lf 7896071241543333707806) (lf 16309199059) (lf 16309199059)) (node (lf 139654084772014) (lf 1130512369127571492) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1466531) (lf 639043) (lf 8707601875600417259542) (lf 1466531)) (node (lf 4094009373) (lf 1144019866924613648) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 1008901980485697582) (lf 53332287348809) (lf 53332287348809)) (node (lf 974937) (lf 1130538758749208632) (lf 974937) (lf 974937))))) (node (node (node (node (lf 1106053) (lf 2056435) (lf 1130533262130511942) (lf 1106053)) (node (lf 1035927981061849222) (lf 734173611149213724) (lf 1107967979624726550) (lf 1035927981061849222)) (node (lf 8523341879) (lf 1144046255204073488) (lf 8523341879) (lf 8523341879)) (node (lf 778315) (lf 9298167918430513791028) (lf 778315) (lf 778315))) (node (node (lf 109960357789828) (lf 3277079) (lf 8707601867903835865096) (lf 109960357789828)) (node (lf 26941189316623) (lf 1144008871808360492) (lf 828753596270444582) (lf 26941189316623)) (node (lf 1035937878814244998) (lf 138550545711156) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843811) (lf 9298239993616737894484) (lf 843811) (lf 843811))) (node (node (lf 44533509398543) (lf 3457357) (lf 738667310071709708) (lf 44533509398543)) (node (lf 64324987412517) (lf 954875276826345539) (lf 1044942872669454404) (lf 64324987412517)) (node (lf 130305886822541) (lf 774704903049543708) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957033566408) (lf 882790748645785614) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 1302683) (lf 100060054863888) (lf 9076626824669780443150) (lf 1302683)) (node (lf 4362543159) (lf 85767141687312) (lf 4362543159) (lf 4362543159)) (node (lf 117112149942421) (lf 783720898397323308) (lf 117112149942421) (lf 117112149942421)) (node (lf 16443662547) (lf 891803996086911014) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 872488965) (lf 1148555360443547838) (lf 1108004263844298840) (lf 872488965)) (node (lf 7046897701) (lf 1008892084880957468) (lf 7305703376888051138596) (lf 7046897701)) (node (lf 11806208975238779568176) (lf 139648446742556) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224371956932425629850) (lf 9298077853035035983936) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 42333143932939) (lf 3309863) (lf 8560081958509419560968) (lf 42333143932939)) (node (lf 96218744414351) (lf 1135014320159031342) (lf 9076861025044543668262) (lf 96218744414351)) (node (lf 44535120437257) (lf 117660629778496) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 747682759421771784) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14161191059) (lf 3424599) (lf 828739302619283468) (lf 14161191059)) (node (lf 103916265447573) (lf 138551552344142) (lf 9076843028238220197958) (lf 103916265447573)) (node (lf 44535523156041) (lf 9371864809538799108124) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507057873069) (lf 1130504671472320532) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 103914386137229) (lf 131954482479120) (lf 6789140490831622602772) (lf 103914386137229)) (node (lf 516147) (lf 1080958476085461008) (lf 516147) (lf 516147)) (node (lf 48934106488855) (lf 8855355984270085161004) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664330421) (lf 882802294390292528) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 13221666949) (lf 8389402689) (lf 7969624018563054534664) (lf 13221666949)) (node (lf 1417261) (lf 918821190502998046) (lf 7969876235535350530084) (lf 1417261)) (node (lf 1613893) (lf 98967589650476) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 918844280381472840) (lf 14832804045) (lf 14832804045))) (node (node (lf 918820095354028164) (lf 3473717) (lf 9002893888271801679880) (lf 918820095354028164)) (node (lf 62125695688721) (lf 918839882200670272) (lf 972874282441506864) (lf 62125695688721)) (node (lf 119310502109321) (lf 123158993305676) (lf 119310502109321) (lf 119310502109321)) (node (lf 16443547845) (lf 1130533257969762312) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108525670533) (lf 3244397) (lf 675618014800035854) (lf 117108525670533)) (node (lf 30239992635415) (lf 1135030262339436640) (lf 30239992635415) (lf 30239992635415)) (node (lf 62128917192777) (lf 7895990176750040891422) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 1062934734277804054) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 15101075613) (lf 13087653934) (lf 8560181044298291658772) (lf 15101075613)) (node (lf 2056371) (lf 918834384642424848) (lf 2056371) (lf 2056371)) (node (lf 135804116164807) (lf 8264961095818015064110) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310192311) (lf 882806692436803640) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 13355786375) (lf 3211529) (lf 7305577260705321746440) (lf 13355786375)) (node (lf 130303739125901) (lf 864785690951942188) (lf 8560262117887677497380) (lf 130303739125901)) (node (lf 8412670170696942895236) (lf 112161863598126) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321431) (lf 8265096220299510841420) (lf 15101321431) (lf 15101321431))) (node (node (lf 81605370651179753903570950) (lf 3178821) (lf 9076861008551869251592) (lf 81605370651179753903570950)) (node (lf 1080969475564880044) (lf 1144021520621748288) (lf 8560181064089500958776) (lf 1080969475564880044)) (node (lf 1679437) (lf 131955757547606) (lf 1679437) (lf 1679437)) (node (lf 1892519) (lf 882790748511567884) (lf 1892519) (lf 1892519))) (node (node (lf 10256777044239291965446) (lf 3383707) (lf 747675608838094862) (lf 10256777044239291965446)) (node (lf 135801968418983) (lf 12080021520) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309182611) (lf 918821190637289502) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 137999715794980) (lf 7584194665) (lf 7584194665))) (node (node (lf 125906229502117) (lf 14228676692) (lf 8560036930209727168534) (lf 125906229502117)) (node (lf 12953559213) (lf 954875276826345488) (lf 12953559213) (lf 12953559213)) (node (lf 5973385289) (lf 8265096203806836424750) (lf 5973385289) (lf 5973385289)) (node (lf 7986683961) (lf 138001863278660) (lf 7986683961) (lf 7986683961))))) (node (node (node (node (lf 1597573) (lf 8389566557) (lf 138003205521488) (lf 1597573)) (node (lf 2617548809) (lf 783715955829489692) (lf 6494001601647080685604) (lf 2617548809)) (node (lf 12953575607) (lf 95667980976156) (lf 12953575607) (lf 12953575607)) (node (lf 1810635) (lf 8265006136212335362102) (lf 1810635) (lf 1810635))) (node (node (lf 1006739467) (lf 3473693) (lf 7231871349203642138632) (lf 1006739467)) (node (lf 11142112670088899674150) (lf 918829992434565166) (lf 9002839861568947552294) (lf 11142112670088899674150)) (node (lf 44535120453701) (lf 112162400469046) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990885) (lf 9298240000213807661152) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398537) (lf 3457359) (lf 9002749775282748817420) (lf 44533509398537)) (node (lf 64324987297813) (lf 1080976068271767619) (lf 8707836088069808390212) (lf 64324987297813)) (node (lf 1062962225558880396) (lf 8264952078723155656732) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1925323) (lf 1130531059349127182) (lf 1925323) (lf 1925323))) (node (node (lf 33537050976269) (lf 109955995164688) (lf 7969885230639977381902) (lf 33537050976269)) (node (lf 466997) (lf 963857187447488528) (lf 466997) (lf 466997)) (node (lf 119311307415701) (lf 7527082324569524437036) (lf 119311307415701) (lf 119311307415701)) (node (lf 16309182643) (lf 972868789379727398) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 1409392645) (lf 8523849793) (lf 1130537662458789992) (lf 1409392645)) (node (lf 7046832137) (lf 1080971123422527516) (lf 8707655926492527198244) (lf 7046832137)) (node (lf 12953559225) (lf 100066161770526) (lf 12953559225) (lf 12953559225)) (node (lf 8389402717) (lf 1135012667535769664) (lf 8389402717) (lf 8389402717))) (node (node (lf 42334217805837) (lf 3375405) (lf 7305739390291907379208) (lf 42334217805837)) (node (lf 11745419407) (lf 98961281540148) (lf 8560118009296671146032) (lf 11745419407)) (node (lf 57730333810761) (lf 139650862661696) (lf 57730333810761) (lf 57730333810761)) (node (lf 7047258181) (lf 828747552714588168) (lf 7047258181) (lf 7047258181))) (node (node (lf 7748434236364146507923) (lf 3391835) (lf 9076626823570268815372) (lf 7748434236364146507923)) (node (lf 134702591025301) (lf 963886881576763476) (lf 1108004263508508752) (lf 134702591025301)) (node (lf 53331750412361) (lf 1144000075715428380) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091621) (lf 1130531059751780372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10551960965571011592206) (lf 139646432993296) (lf 7969732111551181389844) (lf 10551960965571011592206)) (node (lf 94905178124558540946620442) (lf 95662746484752) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 103366625961301253300994070) (lf 8855401020266358947884) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1135041812513849524) (lf 96767425773616) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1543577607) (lf 7584096321) (lf 6124958618387998687240) (lf 1543577607)) (node (lf 59926403915789) (lf 954849988058832926) (lf 9076680879959936892964) (lf 59926403915789)) (node (lf 97926681079912863791333380) (lf 112161729380396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832738461) (lf 1135017065582280776) (lf 14832738461) (lf 14832738461))) (node (node (lf 918828892453707908) (lf 3359035) (lf 8560181037701221892104) (lf 918828892453707908)) (node (lf 35737416605713) (lf 954868679756505152) (lf 9002983982254581809200) (lf 35737416605713)) (node (lf 972888033719779464) (lf 14227767374) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892455) (lf 1130538755527983112) (lf 1892455) (lf 1892455))) (node (node (lf 954848892909928580) (lf 3252619) (lf 6493992582353198022670) (lf 954848892909928580)) (node (lf 93696104730989123407855638) (lf 1144037463741677664) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 101553901350691461298487368) (lf 9371729702649489375262) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 17114734823) (lf 1130500274499485732) (lf 17114734823) (lf 17114734823))) (node (node (lf 123158188507292) (lf 12214362166) (lf 6125057705276382412822) (lf 123158188507292)) (node (lf 9224227824150015983770) (lf 1135007169977434128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8191327264458147414166) (lf 7896071250339426730030) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1144050111280234678) (lf 101165472284728) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 11208417415) (lf 3195149) (lf 7231799291609604079624) (lf 11208417415)) (node (lf 103915728511117) (lf 94568939372588) (lf 8707908128071660404772) (lf 103915728511117)) (node (lf 56630687948871) (lf 123156980039726) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967038111) (lf 963886874261880910) (lf 14967038111) (lf 14967038111))) (node (node (lf 96217938911367) (lf 3293509) (lf 6789041407241773760524) (lf 96217938911367)) (node (lf 3691421747) (lf 109956397858883) (lf 1098979471933440056) (lf 3691421747)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 137998105182220) (lf 1908841) (lf 1908841))) (node (node (lf 100615985488007) (lf 1335312) (lf 7969786151448175050766) (lf 100615985488007)) (node (lf 135801968320663) (lf 13690830864) (lf 135801968320663) (lf 135801968320663)) (node (lf 64327403610181) (lf 1080950779504345118) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129722499121) (lf 1130531060825522212) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1026915284114751620) (lf 15033172035) (lf 9076590800270807924758) (lf 1026915284114751620)) (node (lf 12685058205) (lf 1144026463994478608) (lf 12685058205) (lf 12685058205)) (node (lf 119311441764553) (lf 9371954891426951331886) (lf 119311441764553) (lf 119311441764553)) (node (lf 7852597337) (lf 1062957274601717828) (lf 7852597337) (lf 7852597337))))) (node (node (node (node (lf 1597575) (lf 1139548161054703804) (lf 138004547862608) (lf 1597575)) (node (lf 7046832167) (lf 900805692213452828) (lf 747687703466000420) (lf 7046832167)) (node (lf 12819292335) (lf 109961632350236) (lf 12819292335) (lf 12819292335)) (node (lf 1827019) (lf 8855446061760190873654) (lf 1827019) (lf 1827019))) (node (node (lf 13624254603) (lf 3408159) (lf 8560036922513145774088) (lf 13624254603)) (node (lf 97318524510375) (lf 954858784151855150) (lf 8560181054193896308774) (lf 97318524510375)) (node (lf 48933703852103) (lf 123157516910646) (lf 48933703852103) (lf 48933703852103)) (node (lf 1990887) (lf 698134917183275016) (lf 1990887) (lf 1990887))) (node (node (lf 10035389090457605734408) (lf 3244369) (lf 747674509326467084) (lf 10035389090457605734408)) (node (lf 93091568025198314593222676) (lf 1144026466477916236) (lf 1044943972181082182) (lf 93091568025198314593222676)) (node (lf 44535523139599) (lf 7896071240443822080028) (lf 44535523139599) (lf 44535523139599)) (node (lf 68727060930637) (lf 698140415546802196) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478164998020038606868) (lf 10939383824) (lf 1062927584633421838) (lf 10478164998020038606868)) (node (lf 105565532897460) (lf 783720896249823248) (lf 105565532897460) (lf 105565532897460)) (node (lf 134705007206549) (lf 7896071249239915102252) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 1062940781927301158) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 9463472261) (lf 8523751521) (lf 1108015261108060268) (lf 9463472261)) (node (lf 3154485291) (lf 1144000075715338268) (lf 7305739405685070168100) (lf 3154485291)) (node (lf 565315) (lf 10603839518) (lf 565315) (lf 565315)) (node (lf 6241820701) (lf 9371900858127027437632) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049483) (lf 3359023) (lf 8707691939896383438856) (lf 95118293049483)) (node (lf 35737416622125) (lf 1144013272338382900) (lf 7305793455477668479024) (lf 35737416622125)) (node (lf 99135754527527676485877828) (lf 117661166649416) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1130512367248523272) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190509573) (lf 3539291) (lf 9076861010750892507148) (lf 46731190509573)) (node (lf 9002857885867424759956) (lf 1135023667417153620) (lf 9076843038133824847960) (lf 9002857885867424759956)) (node (lf 53331750412305) (lf 9298167905236374257692) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091565) (lf 1130493676490096662) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671546511) (lf 10940039198) (lf 6789149498030877360148) (lf 10671546511)) (node (lf 1548443) (lf 1135002771930857488) (lf 1548443) (lf 1548443)) (node (lf 119311441748167) (lf 9371954890327439704108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 1130522265537675312) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 2617368583) (lf 3227907) (lf 7305550239107557474312) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 1080971123556745246) (lf 8707755005684329529380) (lf 90673421238059478307651596)) (node (lf 112713432342661) (lf 123156845821996) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523620447) (lf 9298122893429356281928) (lf 8523620447) (lf 8523620447))) (node (node (lf 25840603766799) (lf 3350935) (lf 1044909887320621064) (lf 25840603766799)) (node (lf 7583703057) (lf 1080969474624847936) (lf 9003074054247129382960) (lf 7583703057)) (node (lf 1044953874296242312) (lf 16912449614) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7986798631) (lf 738675560435449868) (lf 7986798631) (lf 7986798631))) (node (node (lf 954862087519248516) (lf 3219847) (lf 738668409583337486) (lf 954862087519248516)) (node (lf 135802102669491) (lf 1144046257687216240) (lf 135802102669491) (lf 135802102669491)) (node (lf 101553901350691461164236816) (lf 9297969747952281223198) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114652847) (lf 1130511269615927332) (lf 17114652847) (lf 17114652847))) (node (node (lf 352291) (lf 13087801408) (lf 7305649325995941199894) (lf 352291)) (node (lf 4362575901) (lf 954868679756480528) (lf 4362575901) (lf 4362575901)) (node (lf 9076798001593970114710) (lf 7822320302841473335342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974965) (lf 1130531062167699512) (lf 974965) (lf 974965)))) (node (node (node (lf 1122313) (lf 3244303) (lf 6125057697579801018376) (lf 1122313)) (node (lf 130303739076749) (lf 1008900885470511148) (lf 6789194543922755797030) (lf 130303739076749)) (node (lf 98531217785703672605851654) (lf 100067638165556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 1080987063388209230) (lf 6510288977) (lf 6510288977))) (node (node (lf 95668115988618) (lf 3227975) (lf 6051198665889813790732) (lf 95668115988618)) (node (lf 12282388627) (lf 1080973874818842696) (lf 8707908139066776682552) (lf 12282388627)) (node (lf 100344827939109294114947084) (lf 139654889193596) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 860233) (lf 1130533258238197772) (lf 860233) (lf 860233))) (node (node (lf 819742003734659206) (lf 107212852920336) (lf 9076590795872761413646) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 15033171984) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 102762974726248130400632900) (lf 8855401012569777553438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7583965233) (lf 1130538757407031332) (lf 7583965233) (lf 7583965233))) (node (node (lf 3691372583) (lf 16107044931) (lf 7969822184643240591382) (lf 3691372583)) (node (lf 16980091037) (lf 138546787237904) (lf 16980091037) (lf 16980091037)) (node (lf 119311374647496) (lf 8265006135112823734324) (lf 119311374647496) (lf 119311374647496)) (node (lf 729145) (lf 1130538759554515012) (lf 729145) (lf 729145)))))) (node (node (node (node (node (lf 155653) (lf 1007731) (lf 1044943973456347206) (lf 155653)) (node (lf 819750800901554310) (lf 17046986878) (lf 891795194960723990) (lf 819750800901554310)) (node (lf 8523358271) (lf 1080981565829988368) (lf 8523358271) (lf 8523358271)) (node (lf 761931) (lf 8265096207105371308084) (lf 761931) (lf 761931))) (node (node (lf 9195012228) (lf 3195157) (lf 738665111048454152) (lf 9195012228)) (node (lf 8707709974640019669132) (lf 1135001675037114412) (lf 8707655927592038826022) (lf 8707709974640019669132)) (node (lf 127008023044231) (lf 117659824472116) (lf 127008023044231) (lf 127008023044231)) (node (lf 843877) (lf 8855401042256591503444) (lf 843877) (lf 843877))) (node (node (lf 44531361898509) (lf 3375437) (lf 6789140486433576091660) (lf 44531361898509)) (node (lf 31339638579237) (lf 112161125417036) (lf 8707755023276515573828) (lf 31339638579237)) (node (lf 130305886871693) (lf 9371657643955939688476) (lf 130305886871693) (lf 130305886871693)) (node (lf 1080992019110461640) (lf 1130494775464869902) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 237595) (lf 95668450738192) (lf 8560117990604973473806) (lf 237595)) (node (lf 3825655861) (lf 864776894657298448) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771155) (lf 9372080983420424912926) (lf 134704738771155) (lf 134704738771155)) (node (lf 132506990739632) (lf 1130504672680280102) (lf 132506990739632) (lf 132506990739632)))) (node (node (node (lf 1597587) (lf 14093884496544902398014) (lf 1044953871208480856) (lf 1597587)) (node (lf 3288637449) (lf 85767142006812) (lf 9076545771971115532324) (lf 3288637449)) (node (lf 17114325151) (lf 123155772080156) (lf 17114325151) (lf 17114325151)) (node (lf 1728667) (lf 7822338327135587500096) (lf 1728667) (lf 1728667))) (node (node (lf 1155085) (lf 3162407) (lf 7305703361494888349704) (lf 1155085)) (node (lf 11879702695) (lf 1080959575597277230) (lf 8707908129171172032550) (lf 11879702695)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 698140414741495816) (lf 1925283) (lf 1925283))) (node (node (lf 3422740499) (lf 3539285) (lf 8560081960708442816524) (lf 3422740499)) (node (lf 134702322573477) (lf 131948912164931) (lf 9076770970644182138950) (lf 134702322573477)) (node (lf 12322785372643846045710) (lf 7896125283639350624284) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 110016824881924623227781164) (lf 792718756500865044) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14832345237) (lf 123156241842192) (lf 6051207677487115059220) (lf 14832345237)) (node (lf 499763) (lf 918828887084204048) (lf 499763) (lf 499763)) (node (lf 9003002017000365523092) (lf 7822338316140471222316) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 134706483601589) (lf 828759092217905179) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 11074117765) (lf 1024065) (lf 6493884492663606050824) (lf 11074117765)) (node (lf 11745452171) (lf 810734798842003486) (lf 9002839860469435924516) (lf 11745452171)) (node (lf 1630403) (lf 138549069316126) (lf 1630403) (lf 1630403)) (node (lf 15101305037) (lf 9298239982621621616704) (lf 15101305037) (lf 15101305037))) (node (node (lf 112711552835717) (lf 3375413) (lf 7969876220142187741192) (lf 112711552835717)) (node (lf 7583703087) (lf 1135007169977540662) (lf 7969885249331675054128) (lf 7583703087)) (node (lf 119310502125705) (lf 13690847308) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 1044920334828765192) (lf 16443613413) (lf 16443613413))) (node (node (lf 99516339626131) (lf 3514795) (lf 6493929531958414721038) (lf 99516339626131)) (node (lf 31339772796967) (lf 1135024762163740739) (lf 31339772796967) (lf 31339772796967)) (node (lf 62128917192781) (lf 9297933719155262193694) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127393965) (lf 972862741730230294) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12953313437) (lf 13087637548) (lf 8560117993903508357140) (lf 12953313437)) (node (lf 2056383) (lf 954862082686615568) (lf 2056383) (lf 2056383)) (node (lf 135804250415303) (lf 8264952088618760306734) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805995245751) (lf 1130537658700693552) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 9597689991) (lf 3514795) (lf 9002650693891923230728) (lf 9597689991)) (node (lf 130304007577771) (lf 878297596391964716) (lf 1062939679261327396) (lf 130304007577771)) (node (lf 8412670172896167502018) (lf 100067235512366) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523604047) (lf 1080976068271784012) (lf 8523604047) (lf 8523604047))) (node (node (lf 43433863536651) (lf 3506497) (lf 8707908112678497615880) (lf 43433863536651)) (node (lf 132504104607917) (lf 1135014321366990912) (lf 9076680890955053170744) (lf 132504104607917)) (node (lf 15772262603) (lf 138552693194836) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130500272888872972) (lf 15638257831) (lf 15638257831))) (node (node (lf 10256632915856606773254) (lf 3506557) (lf 9076536752677232869390) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 10603446288) (lf 135802102669479) (lf 135802102669479)) (node (lf 14295916691) (lf 8855301933377975222302) (lf 14295916691) (lf 14295916691)) (node (lf 139654084739246) (lf 90165322481691) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1351717) (lf 1597518) (lf 9002749780780306956310) (lf 1351717)) (node (lf 8389107757) (lf 918844280247222288) (lf 8389107757) (lf 8389107757)) (node (lf 6510288983) (lf 1080959575597367342) (lf 6510288983) (lf 6510288983)) (node (lf 974905) (lf 891820488761327684) (lf 974905) (lf 974905))))) (node (node (node (node (lf 1138821) (lf 2056427) (lf 1130537660177088582) (lf 1138821)) (node (lf 8486322024707295297670) (lf 711654507528044572) (lf 8560262110191096102934) (lf 8486322024707295297670)) (node (lf 4228243487) (lf 1144052852273938448) (lf 4228243487) (lf 4228243487)) (node (lf 104576584825608356753915930) (lf 9371954894725486215220) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 13422895238) (lf 3375389) (lf 9002749773083725561864) (lf 13422895238)) (node (lf 25841409253391) (lf 819750794189783086) (lf 7969822193439333613606) (lf 25841409253391)) (node (lf 8486466154191170060422) (lf 139650057355316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106994141370981130044981282) (lf 8855446079352376918102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 26939175837705) (lf 3490125) (lf 7969732107153134878732) (lf 26939175837705)) (node (lf 31339638464533) (lf 963882476215304259) (lf 1062957271447371844) (lf 31339638464533)) (node (lf 130306960629901) (lf 7895981168451274506268) (lf 130306960629901) (lf 130306960629901)) (node (lf 1941739) (lf 1130511268139532302) (lf 1941739) (lf 1941739))) (node (node (lf 1269907) (lf 105564055535632) (lf 7305793436785970806798) (lf 1269907)) (node (lf 466999) (lf 1080949679992307728) (lf 466999) (lf 466999)) (node (lf 134705007239381) (lf 7895990184446622285868) (lf 134705007239381) (lf 134705007239381)) (node (lf 16443662515) (lf 1130512369261789222) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1409359877) (lf 1040509) (lf 1062977065811017832) (lf 1409359877)) (node (lf 7046733833) (lf 1008913529384468508) (lf 792723699739787300) (lf 7046733833)) (node (lf 12953575609) (lf 94568603549726) (lf 12953575609) (lf 12953575609)) (node (lf 1810525) (lf 9371864829330008408128) (lf 1810525) (lf 1810525))) (node (node (lf 24740957921293) (lf 3326247) (lf 8707655911099364409352) (lf 24740957921293)) (node (lf 11745452199) (lf 1144009973803499566) (lf 7231952435987167510576) (lf 11745452199)) (node (lf 57730333745221) (lf 123158187999296) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876069) (lf 1130494775062216712) (lf 1876069) (lf 1876069))) (node (node (lf 12013723795) (lf 3539287) (lf 7969822179145682452492) (lf 12013723795)) (node (lf 134702859493557) (lf 139646433083459) (lf 9076861042636729712710) (lf 134702859493557)) (node (lf 53331750412365) (lf 1008892084881047580) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127639757) (lf 891797948303196180) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 8117414155484147122316) (lf 138549404860432) (lf 7231862348601457147924) (lf 8117414155484147122316)) (node (lf 516139) (lf 1135001672419213328) (lf 516139) (lf 516139)) (node (lf 65426915254295) (lf 9298077842039919706156) (lf 65426915254295) (lf 65426915254295)) (node (lf 134705544077493) (lf 1130511270421233712) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221798021) (lf 925793) (lf 8559919828922833928200) (lf 13221798021)) (node (lf 26941055082509) (lf 89620801503262) (lf 8560172045895129923620) (lf 26941055082509)) (node (lf 46734412161093) (lf 100067101294636) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353237) (lf 8855355999663247949896) (lf 16980353237) (lf 16980353237))) (node (node (lf 918828891447050372) (lf 3522869) (lf 9076680864566774104072) (lf 918828891447050372)) (node (lf 4362477613) (lf 918841539252813888) (lf 1044931877553176624) (lf 4362477613)) (node (lf 128106595131529) (lf 131955086458956) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 1098963530357309448) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136348821) (lf 3285391) (lf 7969669057857863204878) (lf 117110136348821)) (node (lf 34638307581975) (lf 1135030259721961539) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750363153) (lf 8264925058224903012382) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 747687708499165220) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12886196380) (lf 12080930868) (lf 1044916484390387732) (lf 12886196380)) (node (lf 1400987) (lf 100060793061392) (lf 1400987) (lf 1400987)) (node (lf 118211661586583) (lf 9297978763947629002798) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 1130511270958104632) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 10134610055) (lf 3227913) (lf 666607517010395144) (lf 10134610055)) (node (lf 103915728511141) (lf 900814494413422636) (lf 8707836070477622345764) (lf 103915728511141)) (node (lf 8412670172895966150788) (lf 11677581358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114603743) (lf 9371909871923351961676) (lf 17114603743) (lf 17114603743))) (node (node (lf 81605370723237347941498886) (lf 3195205) (lf 5534662810227242549260) (lf 81605370723237347941498886)) (node (lf 131954281685166) (lf 918844280247222307) (lf 9076689898154307928120) (lf 131954281685166)) (node (lf 59928820162629) (lf 138552827412566) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781959) (lf 1130511268005314572) (lf 16577781959) (lf 16577781959))) (node (node (lf 100615985488019) (lf 3408255) (lf 8560036925811680657422) (lf 100615985488019)) (node (lf 135801968418967) (lf 12214255632) (lf 135801968418967) (lf 135801968418967)) (node (lf 8929188018558074372242) (lf 9298077834343338311710) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695761) (lf 972867689868099620) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125905692565637) (lf 14362001443) (lf 6789194535126662774806) (lf 125905692565637)) (node (lf 12953559197) (lf 963882476215304208) (lf 12953559197) (lf 12953559197)) (node (lf 6510288969) (lf 8855401021365870575662) (lf 6510288969) (lf 6510288969)) (node (lf 958569) (lf 972885279906660420) (lf 958569) (lf 958569))))) (node (node (node (node (lf 1138823) (lf 114852565098911132447113276) (lf 127553751547984) (lf 1138823)) (node (lf 7046750245) (lf 819740898585133084) (lf 6789149506826970382372) (lf 7046750245)) (node (lf 12953575599) (lf 98966515908636) (lf 12953575599) (lf 12953575599)) (node (lf 2056413) (lf 9371810780636921724982) (lf 2056413) (lf 2056413))) (node (node (lf 2885804043) (lf 3490077) (lf 7305658325498614562824) (lf 2885804043)) (node (lf 11142049619144025096206) (lf 918841538044854318) (lf 8560172046994641551398) (lf 11142049619144025096206)) (node (lf 48933166964805) (lf 12214452278) (lf 48933166964805) (lf 48933166964805)) (node (lf 1876163) (lf 9372026976508780085344) (lf 1876163) (lf 1876163))) (node (node (lf 10035244958226898321416) (lf 3539279) (lf 9076536751577721241612) (lf 10035244958226898321416)) (node (lf 93091568025198314593337380) (lf 1080976073842098252) (lf 8707908145663846449220) (lf 93091568025198314593337380)) (node (lf 1062970472097464460) (lf 8264961085922410414108) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1925291) (lf 1062934733740933134) (lf 1925291) (lf 1925291))) (node (node (lf 51129237020685) (lf 112161125400592) (lf 9076689875064563744782) (lf 51129237020685)) (node (lf 532537) (lf 1080950779503951888) (lf 532537) (lf 532537)) (node (lf 134704738771093) (lf 8264952087519248678956) (lf 134704738771093) (lf 134704738771093)) (node (lf 9224480056519836713138) (lf 1130522264866586662) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630618117) (lf 1040497) (lf 1130538761970434152) (lf 4630618117)) (node (lf 7046897673) (lf 1134992876326379548) (lf 9002803831672416895012) (lf 7046897673)) (node (lf 12953559217) (lf 105563719991326) (lf 12953559217) (lf 12953559217)) (node (lf 6510321693) (lf 1144019866924728384) (lf 6510321693) (lf 6510321693))) (node (node (lf 80999653353768227677749252) (lf 3391789) (lf 828737103596027912) (lf 80999653353768227677749252)) (node (lf 7010555477762724118670) (lf 954870335466537012) (lf 8707691961886615994416) (lf 7010555477762724118670)) (node (lf 48933703852041) (lf 112163608428616) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852630117) (lf 1130504670667014152) (lf 7852630117) (lf 7852630117))) (node (node (lf 1220629) (lf 3440987) (lf 891789697402585100) (lf 1220629)) (node (lf 134702322458773) (lf 1008922871206674499) (lf 1062977062656868432) (lf 134702322458773)) (node (lf 62127843434569) (lf 8265096193911231774748) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823949) (lf 1062934734143586324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10551960982613777399830) (lf 139651063988240) (lf 8560027921910960783380) (lf 10551960982613777399830)) (node (lf 1564861) (lf 963865983540641808) (lf 1564861) (lf 1564861)) (node (lf 103367511432038939215151126) (lf 9371909854331165917228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1103514964915290292) (lf 138000521101360) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2617319431) (lf 3162371) (lf 6493893499862860808200) (lf 2617319431)) (node (lf 90671650296583557193433100) (lf 963857187447791646) (lf 891802891542118436) (lf 90671650296583557193433100)) (node (lf 97926681115941660810297348) (lf 11543363628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16980353181) (lf 7896161336625625464904) (lf 16980353181) (lf 16980353181))) (node (node (lf 1171471) (lf 3391803) (lf 8707754990291166740488) (lf 1171471)) (node (lf 62126769446957) (lf 963875879145463872) (lf 9076770958549554233392) (lf 62126769446957)) (node (lf 1044945627757707400) (lf 14362001486) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7047274567) (lf 698136016963354636) (lf 7047274567) (lf 7047274567))) (node (node (lf 954862087519248530) (lf 3424633) (lf 6789140487533087719438) (lf 954862087519248530)) (node (lf 93696104703966975552176150) (lf 1135039058432458864) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 101553310987325458780586000) (lf 7084360459103108497438) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175128751) (lf 828752501791981604) (lf 16175128751) (lf 16175128751))) (node (node (lf 15033958558) (lf 13087719478) (lf 6493992586751244533782) (lf 15033958558)) (node (lf 1548349) (lf 1144014369366392848) (lf 1548349) (lf 1548349)) (node (lf 9076798002144061571222) (lf 8265006131814288850990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 138001057972280) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 13355901063) (lf 3244301) (lf 7969669054559328321544) (lf 13355901063)) (node (lf 130304812916909) (lf 94563235029036) (lf 9003056033251550101540) (lf 130304812916909)) (node (lf 47834057990151) (lf 131953073193006) (lf 47834057990151) (lf 47834057990151)) (node (lf 17114587295) (lf 1008923970718318670) (lf 17114587295) (lf 17114587295))) (node (node (lf 783713206178758790) (lf 3342661) (lf 639588118269378572) (lf 783713206178758790)) (node (lf 12282405043) (lf 109964249645128) (lf 1107986671322398776) (lf 12282405043)) (node (lf 100344827939109294114947140) (lf 139653010145376) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860261) (lf 1044920335097200652) (lf 860261) (lf 860261))) (node (node (lf 118208171532423) (lf 548880) (lf 8560081961807954444302) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 638992) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972254741) (lf 1134993975838097438) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584161873) (lf 1062939682415673380) (lf 7584161873) (lf 7584161873))) (node (node (lf 1026919682161262724) (lf 15033983072) (lf 7231952421693516349462) (lf 1026919682161262724)) (node (lf 16980091061) (lf 116553870327824) (lf 16980091061) (lf 16980091061)) (node (lf 123709622509769) (lf 9298239972726016966702) (lf 123709622509769) (lf 123709622509769)) (node (lf 7852597305) (lf 1130533261996294212) (lf 7852597305) (lf 7852597305))))) (node (node (node (node (lf 1204363) (lf 1139548161054572732) (lf 134150821412944) (lf 1204363)) (node (lf 3825524745) (lf 918823944650850332) (lf 7969741127546529169444) (lf 3825524745)) (node (lf 12819292319) (lf 112160655638556) (lf 12819292319) (lf 12819292319)) (node (lf 2056415) (lf 9298167919530025418806) (lf 2056415) (lf 2056415))) (node (node (lf 11476787339) (lf 3440927) (lf 8707610875103090622472) (lf 11476787339)) (node (lf 97318524510351) (lf 1008901984982138926) (lf 972868784883367974) (lf 97318524510351)) (node (lf 57729796874311) (lf 131953610063926) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892547) (lf 1130480481410842632) (lf 1892547) (lf 1892547))) (node (node (lf 1204243) (lf 3375445) (lf 6789194529629104635916) (lf 1204243)) (node (lf 101716973740197) (lf 1144026463994478659) (lf 1062958370958999622) (lf 101716973740197)) (node (lf 44535523106831) (lf 8265006121918684200988) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727060930605) (lf 738675560972320788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10478164998020038606860) (lf 5235040272) (lf 9002983963562884136974) (lf 10478164998020038606860)) (node (lf 12416630964) (lf 810742494416699408) (lf 12416630964) (lf 12416630964)) (node (lf 134704470204565) (lf 8265006130714777223212) (lf 134704470204565) (lf 134704470204565)) (node (lf 7852433461) (lf 1130533259983028262) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 10000343173) (lf 8523751489) (lf 1130538762238869612) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1144021518205829148) (lf 828752496758816804) (lf 90068884478223274941366282)) (node (lf 581699) (lf 116558836432926) (lf 581699) (lf 581699)) (node (lf 8389369933) (lf 9371909865326282195008) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093899) (lf 3408175) (lf 9002839845076273135624) (lf 112710479093899)) (node (lf 26941189365777) (lf 100060793167926) (lf 882802289357127728) (lf 26941189365777)) (node (lf 119310502125765) (lf 123158724870216) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906709733) (lf 85221278613512) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801187861) (lf 3318163) (lf 6051198666989325418510) (lf 46732801187861)) (node (lf 9002839869819446395028) (lf 1144030862041055299) (lf 9076861052532334362712) (lf 9002839869819446395028)) (node (lf 62127843434513) (lf 9371954881531346681884) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057627309) (lf 747682760361295894) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12819095703) (lf 10603749406) (lf 6789194534027151147028) (lf 12819095703)) (node (lf 2056381) (lf 1144009971319816208) (lf 2056381) (lf 2056381)) (node (lf 135804250415315) (lf 9298239971626505338924) (lf 135804250415315) (lf 135804250415315)) (node (lf 8523800631) (lf 1044931880975925296) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4764852231) (lf 3260675) (lf 639585919246123016) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 1134993975838007326) (lf 9002902910864219226148) (lf 90673421238057828838834188)) (node (lf 125908377215173) (lf 131952938975276) (lf 125908377215173) (lf 125908377215173)) (node (lf 6510338079) (lf 8855446071655795523656) (lf 6510338079) (lf 6510338079))) (node (node (lf 43432789811215) (lf 3375425) (lf 1062924286098538504) (lf 43432789811215)) (node (lf 62126769446929) (lf 1080969471201927232) (lf 9076861030542101807152) (lf 62126769446929)) (node (lf 1663051) (lf 17046683726) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1130493675819008012) (lf 6912794663) (lf 6912794663))) (node (node (lf 1237015) (lf 3375485) (lf 7969732108252646506510) (lf 1237015)) (node (lf 105015777091751) (lf 1144046255204073539) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728595) (lf 7896026205547059920926) (lf 1728595) (lf 1728595)) (node (lf 139654084772070) (lf 891802890870751259) (lf 139654084772070) (lf 139654084772070))) (node (node (lf 1351843) (lf 13422362691) (lf 738672807629848598) (lf 1351843)) (node (lf 4094074925) (lf 1008911876090232848) (lf 4094074925) (lf 4094074925)) (node (lf 1777753) (lf 8855337970971087274030) (lf 1777753) (lf 1777753)) (node (lf 7986913385) (lf 1062950677531951160) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1140924423) (lf 3375377) (lf 6493992579054663139336) (lf 1140924423)) (node (lf 6936768500368374268044) (lf 1008900880973979692) (lf 7231916401692590342182) (lf 6936768500368374268044)) (node (lf 98531217821732469624815622) (lf 105565196386356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 1135030259721961550) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 95668115988614) (lf 3260743) (lf 6789068428839538032652) (lf 95668115988614)) (node (lf 16308953267) (lf 1135017065582231619) (lf 9076861034940148318264) (lf 16308953267)) (node (lf 100344827939107644646129676) (lf 6346391615862070296604) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132506789404873) (lf 675618017685717006) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 963857191810515078) (lf 89620801110032) (lf 7231952417295469838350) (lf 963857191810515078)) (node (lf 9076653869361651826838) (lf 16107044880) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762089264516544363790356) (lf 9371909846634584522782) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 792724804284579878) (lf 16175177961) (lf 16175177961))) (node (node (lf 88859811120685952352403462) (lf 16107724912) (lf 8560117995003019984918) (lf 88859811120685952352403462)) (node (lf 1564735) (lf 139646433083408) (lf 1564735) (lf 1564735)) (node (lf 123159866687688) (lf 9298023803242437673012) (lf 123159866687688) (lf 123159866687688)) (node (lf 7047159865) (lf 108862053679174) (lf 7047159865) (lf 7047159865)))))) (node (node (node (node (node (lf 155659) (lf 2072827) (lf 1130531063107223622) (lf 155659)) (node (lf 1035927981531652258) (lf 17046683715) (lf 8560181045397803286550) (lf 1035927981531652258)) (node (lf 4228309039) (lf 1144037459110920208) (lf 4228309039) (lf 4228309039)) (node (lf 1007709) (lf 9371909858729212428340) (lf 1007709) (lf 1007709))) (node (node (lf 109960357789828) (lf 3277077) (lf 7969732104954111623176) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 1135014320024813612) (lf 9002803832771928522790) (lf 8707709976289488437388)) (node (lf 1035945575462789314) (lf 123157382692916) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 876645) (lf 9371909876321398472788) (lf 876645) (lf 876645))) (node (node (lf 26939175854089) (lf 3391821) (lf 7231862344203410636812) (lf 26939175854089)) (node (lf 31339638579221) (lf 112155421147203) (lf 9002902928456405270596) (lf 31339638579221)) (node (lf 130306960629957) (lf 7379472334386467536924) (lf 130306960629957) (lf 130306960629957)) (node (lf 128108541542600) (lf 792718756098211854) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 253979) (lf 95662008287248) (lf 8707691943194918322190) (lf 253979)) (node (lf 3825655861) (lf 900805692213133328) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530389) (lf 7084333445201925619756) (lf 119311307530389) (lf 119311307530389)) (node (lf 111830139851395719213236274) (lf 882796796832153638) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 7158066364012550996100) (lf 17114783967) (lf 1130531064315183192) (lf 7158066364012550996100)) (node (lf 7046832165) (lf 954848888547205148) (lf 6789194542823244169252) (lf 7046832165)) (node (lf 1581121) (lf 131951865233436) (lf 1581121) (lf 1581121)) (node (lf 2056395) (lf 7896125303430559924288) (lf 2056395) (lf 2056395))) (node (node (lf 15944059559947) (lf 3211559) (lf 792708306576998408) (lf 15944059559947)) (node (lf 12819243183) (lf 1135002774548742190) (lf 9003056034351061729318) (lf 12819243183)) (node (lf 48933703852101) (lf 12885540928) (lf 48933703852101) (lf 48933703852101)) (node (lf 1990851) (lf 738675560167014408) (lf 1990851) (lf 1990851))) (node (node (lf 10134659219) (lf 3359063) (lf 9002803818478277361676) (lf 10134659219)) (node (lf 134702322573461) (lf 131954482479182) (lf 8707908146763358076998) (lf 134702322573461)) (node (lf 12322848423588720623630) (lf 8265060165114212745244) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104396091627) (lf 1130500273425743892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12684861581) (lf 131952334995472) (lf 6125057704176870785044) (lf 12684861581)) (node (lf 499755) (lf 94563234840592) (lf 499755) (lf 499755)) (node (lf 1761367) (lf 7896125292435443646508) (lf 1761367) (lf 1761367)) (node (lf 139104664461525) (lf 828759098861748272) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221601413) (lf 8389533793) (lf 6789032397843495747592) (lf 13221601413)) (node (lf 15772016811) (lf 864777994370547742) (lf 7305793448880598712356) (lf 15772016811)) (node (lf 1663171) (lf 139648580960286) (lf 1663171) (lf 1663171)) (node (lf 16980386013) (lf 9372026958916594040896) (lf 16980386013) (lf 16980386013))) (node (node (lf 112711552966797) (lf 3391797) (lf 8560172030501967134728) (lf 112711552966797)) (node (lf 35737416622097) (lf 900825483422752832) (lf 8560181059691454447664) (lf 35737416622097)) (node (lf 128106595147913) (lf 116561923440716) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 1130531058946473992) (lf 15906676933) (lf 15906676933))) (node (node (lf 117110136283283) (lf 3539297) (lf 6789077437138304417806) (lf 117110136283283)) (node (lf 31339772698647) (lf 1144031961552699459) (lf 31339772698647) (lf 31339772698647)) (node (lf 53331750395921) (lf 9371720695450234617886) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167116) (lf 1044920335768289302) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 15100797085) (lf 11678277678) (lf 9002839851673342902292) (lf 15100797085)) (node (lf 1466539) (lf 1135006070465789968) (lf 1466539) (lf 1466539)) (node (lf 119311441649815) (lf 7379517380278345973806) (lf 119311441649815) (lf 119311441649815)) (node (lf 140204310323415) (lf 1107982275759226928) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 10134560903) (lf 3547567) (lf 6493920521460625080328) (lf 10134560903)) (node (lf 95119232770189) (lf 810742501865848876) (lf 1098968476817162276) (lf 95119232770189)) (node (lf 7822338331541218279556) (lf 105564793733166) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6375989279) (lf 1135019264605536332) (lf 6375989279) (lf 6375989279))) (node (node (lf 43433863667727) (lf 3522881) (lf 9003056017858387312648) (lf 43433863667727)) (node (lf 105564995961004) (lf 1144019869408149568) (lf 891813886658396216) (lf 105564995961004)) (node (lf 13758980235) (lf 139652204838996) (lf 13758980235) (lf 13758980235)) (node (lf 2023655) (lf 828747552983023628) (lf 2023655) (lf 2023655))) (node (node (lf 10256777031044682629126) (lf 3539325) (lf 6494001589552452780046) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 11543085072) (lf 135802102669463) (lf 135802102669463)) (node (lf 16309215443) (lf 8855337962174994251806) (lf 16309215443) (lf 16309215443)) (node (lf 139653682086062) (lf 90170356006948) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 3557138469) (lf 14228414548) (lf 9076536757075279380502) (lf 3557138469)) (node (lf 8389107741) (lf 1080973869248479248) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1135002771931119662) (lf 5973401673) (lf 5973401673)) (node (lf 7986815065) (lf 1130512371275055172) (lf 7986815065) (lf 7986815065))))) (node (node (node (node (lf 1204357) (lf 2072701) (lf 1107994368239648838) (lf 1204357)) (node (lf 3288653861) (lf 774708756574732316) (lf 9076843001849941131286) (lf 3288653861)) (node (lf 8523341871) (lf 86871887822876) (lf 8523341871) (lf 8523341871)) (node (lf 1827037) (lf 9372080995515052818484) (lf 1827037) (lf 1827037))) (node (node (lf 13422895236) (lf 3391773) (lf 6494001586253917896712) (lf 13422895236)) (node (lf 34637770711055) (lf 864786790463569966) (lf 8560118003799113007142) (lf 34637770711055)) (node (lf 1035945575395639430) (lf 105565330604086) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892581) (lf 9371954913417183887446) (lf 1892581) (lf 1892581))) (node (node (lf 44531361882121) (lf 3539277) (lf 8560027917512914272268) (lf 44531361882121)) (node (lf 64325255864357) (lf 1008918473160097859) (lf 1098986069003206724) (lf 64325255864357)) (node (lf 1062970472097464516) (lf 8264916049926136627228) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726091) (lf 85221681266702) (lf 15906726091) (lf 15906726091))) (node (node (lf 1269899) (lf 105557613084688) (lf 882783597659455502) (lf 1269899)) (node (lf 4362543157) (lf 1134992876326060048) (lf 4362543157) (lf 4362543157)) (node (lf 121510599237781) (lf 8264925065921484406828) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577880275) (lf 91269867634726) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 2483101701) (lf 8523849841) (lf 1130533264412213352) (lf 2483101701)) (node (lf 3825606665) (lf 1080953531236483100) (lf 7969786163542802956324) (lf 3825606665)) (node (lf 12953575601) (lf 95668115193886) (lf 12953575601) (lf 12953575601)) (node (lf 6510321749) (lf 963875879145553984) (lf 6510321749) (lf 6510321749))) (node (node (lf 42333143965709) (lf 3457321) (lf 9002803816279254106120) (lf 42333143965709)) (node (lf 11745452175) (lf 864790088998453300) (lf 7305739412282139934768) (lf 11745452175)) (node (lf 48933166948361) (lf 131954281152576) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726437) (lf 792718755695558664) (lf 7315726437) (lf 7315726437))) (node (node (lf 14161207443) (lf 3277145) (lf 8560117989505461846028) (lf 14161207443)) (node (lf 101716973625493) (lf 139651063988302) (lf 1044953867785797712) (lf 101716973625493)) (node (lf 62127843434573) (lf 1080949679992717340) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104127639725) (lf 137998642053140) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302559) (lf 138546787147792) (lf 7305649324896429572116) (lf 1302559)) (node (lf 1007679) (lf 864786790262095888) (lf 1007679) (lf 1007679)) (node (lf 65426780905495) (lf 1008900880974069804) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980628) (lf 891809493645049904) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1105927) (lf 925761) (lf 5534662808028219293704) (lf 1105927)) (node (lf 59926672416805) (lf 86866653634590) (lf 8707745998485074772004) (lf 59926672416805)) (node (lf 97926681115943860034904130) (lf 105564659515436) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 14832803997) (lf 9298077857433082495048) (lf 14832803997) (lf 14832803997))) (node (node (lf 918828892453707914) (lf 3359031) (lf 891787498379329544) (lf 918828892453707914)) (node (lf 3288702993) (lf 105558351306816) (lf 8560262124484747264048) (lf 3288702993)) (node (lf 128107668906121) (lf 138552156323916) (lf 128107668906121) (lf 128107668906121)) (node (lf 15369543845) (lf 1130537656016338952) (lf 15369543845) (lf 15369543845))) (node (node (lf 117110136283269) (lf 3482023) (lf 9076473702282449567758) (lf 117110136283269)) (node (lf 65424633159703) (lf 1144037461594194016) (lf 65424633159703) (lf 65424633159703)) (node (lf 62127843385361) (lf 8855220868584682405918) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114734827) (lf 1130494776941264932) (lf 17114734827) (lf 17114734827))) (node (node (lf 15033680028) (lf 12080144436) (lf 9002983966861419020308) (lf 15033680028)) (node (lf 2056363) (lf 963870381587218448) (lf 2056363) (lf 2056363)) (node (lf 135804116066455) (lf 864786791201767470) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365782) (lf 891813891691561016) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 11208351879) (lf 3293449) (lf 8559955857719852957704) (lf 11208351879)) (node (lf 97318390243469) (lf 918828892922937388) (lf 9002983975657512042532) (lf 97318390243469)) (node (lf 1630279) (lf 116559910174766) (lf 1630279) (lf 1630279)) (node (lf 15101321375) (lf 8855446073854818779212) (lf 15101321375) (lf 15101321375))) (node (node (lf 81605370723245044590043142) (lf 3227973) (lf 6051171644292049518604) (lf 81605370723245044590043142)) (node (lf 131954281685164) (lf 918844288233209928) (lf 972878680488017976) (lf 131954281685164)) (node (lf 44535388872717) (lf 139652339056726) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577781927) (lf 891797947766325260) (lf 16577781927) (lf 16577781927))) (node (node (lf 118208171532435) (lf 3473791) (lf 6789194530728616263694) (lf 118208171532435)) (node (lf 105015642742935) (lf 12885426192) (lf 105015642742935) (lf 105015642742935)) (node (lf 1744981) (lf 963857187447881758) (lf 1744981) (lf 1744981)) (node (lf 7584194641) (lf 1130522264732368932) (lf 7584194641) (lf 7584194641))) (node (node (lf 810742502000967812) (lf 14362001475) (lf 7305703369191469744150) (lf 810742502000967812)) (node (lf 16980123837) (lf 1080976068271767568) (lf 16980123837) (lf 16980123837)) (node (lf 12691792317210438565960) (lf 8855446057362144362542) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 958553) (lf 1044942876092203076) (lf 958553) (lf 958553))))) (node (node (node (node (lf 1204359) (lf 139104664527037) (lf 138004279394384) (lf 1204359)) (node (lf 3825606695) (lf 864776894858919964) (lf 7231871364596804927524) (lf 3825606695)) (node (lf 12953575583) (lf 100066027552796) (lf 12953575583) (lf 12953575583)) (node (lf 1810587) (lf 8265105215404137693238) (lf 1810587) (lf 1810587))) (node (node (lf 9597722763) (lf 3522845) (lf 747672310303211528) (lf 9597722763)) (node (lf 11142112670088899674126) (lf 95668451000366) (lf 8707745999584586399782) (lf 11142112670088899674126)) (node (lf 57729259987013) (lf 116560447045686) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876131) (lf 9372081019704308629600) (lf 1876131) (lf 1876131))) (node (node (lf 10035389090457605750796) (lf 3178833) (lf 6494001588452941152268) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 1135019264605519939) (lf 9076861041537218084932) (lf 93091568025198314593337364)) (node (lf 8707854107422429315212) (lf 9297978754052024352796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1130533258372415502) (lf 1941613) (lf 1941613))) (node (node (lf 10478020865789331144716) (lf 112155286855696) (lf 972855590743834638) (lf 10478020865789331144716)) (node (lf 106115288719541) (lf 1134993975837704208) (lf 106115288719541) (lf 106115288719541)) (node (lf 134705007206597) (lf 7527091331768779194412) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157)))) (node (node (node (lf 4630683653) (lf 1040481) (lf 1099008061853302892) (lf 4630683653)) (node (lf 10920940896786177097736) (lf 1135014318951071772) (lf 9076590807967389319204) (lf 10920940896786177097736)) (node (lf 12953526449) (lf 109961766567966) (lf 12953526449) (lf 12953526449)) (node (lf 6241820749) (lf 8855392024062220468288) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000833945388945089052676) (lf 3457325) (lf 7969822176946659196936) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 1008913530995081268) (lf 9002839867066505691184) (lf 1450033)) (node (lf 57729796874249) (lf 13422411848) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693637) (lf 1130511267736879112) (lf 7315693637) (lf 7315693637))) (node (node (lf 29139004465171) (lf 3473755) (lf 972854491232206860) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 1080980466318344259) (lf 1099005860212703312) (lf 6936804533563976614036)) (node (lf 44535523123217) (lf 9371909845535072895004) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507057823917) (lf 1130537656821645332) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10551960982613777399822) (lf 10940022812) (lf 8707601874500905631764) (lf 10551960982613777399822)) (node (lf 1548467) (lf 1008901980485435408) (lf 1548467) (lf 1548467)) (node (lf 103367511405016791359471638) (lf 8855446056262632734764) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1135041811574325428) (lf 972874286937866288) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 4764803079) (lf 3195139) (lf 6789041405042750504968) (lf 4764803079)) (node (lf 90673421238059478307651620) (lf 1008893184392585246) (lf 7969885242734605287460) (lf 90673421238059478307651620)) (node (lf 117111747322053) (lf 116559775957036) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338135) (lf 8855392028460266979400) (lf 6510338135) (lf 6510338135))) (node (node (lf 17043571204107) (lf 3473723) (lf 9002902895471056437256) (lf 17043571204107)) (node (lf 62125695672337) (lf 1008911880586788928) (lf 9003056039848619868208) (lf 62125695672337)) (node (lf 8560262138234951729288) (lf 15033172046) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 1130481581190922252) (lf 7047274535) (lf 7047274535))) (node (node (lf 954862087049461892) (lf 3449251) (lf 7231862345302922264590) (lf 954862087049461892)) (node (lf 93696104730989123407757334) (lf 1135039055815114819) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 101553901283135817486237712) (lf 7822230222052832739358) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114734767) (lf 1130504672546062372) (lf 17114734767) (lf 17114734767))) (node (node (lf 15033958556) (lf 12886237248) (lf 6789140491931134230550) (lf 15033958556)) (node (lf 4362575925) (lf 918839882200645648) (lf 4362575925) (lf 4362575925)) (node (lf 9076770979996205891734) (lf 8855301942174068244526) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1144050110474928310) (lf 972878684984377400) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 13356032135) (lf 3162383) (lf 8559964864919107715080) (lf 13356032135)) (node (lf 130304007577741) (lf 107213927071788) (lf 9076843009546522525732) (lf 130304007577741)) (node (lf 98531217821735768226848834) (lf 138550143057966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1843297) (lf 1080981565829988430) (lf 1843297) (lf 1843297))) (node (node (lf 86871016292486) (lf 3162439) (lf 7969633027961332547596) (lf 86871016292486)) (node (lf 12148170899) (lf 954873077803057219) (lf 8560262128882793775160) (lf 12148170899)) (node (lf 100344237589254090412032012) (lf 138554572243056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584161865) (lf 1130531059214909452) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782210711) (lf 1597456) (lf 8707655914397899292686) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 14227767312) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 64327403610133) (lf 1144001175227056158) (lf 64327403610133) (lf 64327403610133)) (node (lf 7584161841) (lf 1130533259848810532) (lf 7584161841) (lf 7584161841))) (node (node (lf 8412526040113556504708) (lf 16107044899) (lf 7305739397988488773654) (lf 8412526040113556504708)) (node (lf 12684992669) (lf 117653516173328) (lf 12684992669) (lf 12684992669)) (node (lf 123709622493385) (lf 8264961099116549947444) (lf 123709622493385) (lf 123709622493385)) (node (lf 860249) (lf 1130537660042870852) (lf 860249) (lf 860249))))) (node (node (node (node (lf 1335435) (lf 1139548160517701820) (lf 138005084799056) (lf 1335435)) (node (lf 7046897703) (lf 918820090991370268) (lf 8560036937906308562980) (lf 7046897703)) (node (lf 17114325175) (lf 10469621788) (lf 17114325175) (lf 17114325175)) (node (lf 1826971) (lf 9371954895824997842998) (lf 1826971) (lf 1826971))) (node (node (lf 13624270987) (lf 3473695) (lf 9002758780282980319240) (lf 13624270987)) (node (lf 11879702699) (lf 1008901980485607470) (lf 1044926379995037734) (lf 11879702699)) (node (lf 44535120453641) (lf 138550679928886) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892515) (lf 698136016694919176) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3391829) (lf 7305703363693911605260) (lf 1543675923)) (node (lf 101716973740181) (lf 1144026468625399884) (lf 1098987168514834502) (lf 101716973740181)) (node (lf 52232238784527) (lf 9298023790048298139676) (lf 52232238784527) (lf 52232238784527)) (node (lf 62129722466349) (lf 1130493676355878932) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 85837127663780156267462668) (lf 13086867472) (lf 9076770939857856561166) (lf 85837127663780156267462668)) (node (lf 12886417590) (lf 819749693805658128) (lf 12886417590) (lf 12886417590)) (node (lf 9003002018649834406084) (lf 8855301941074556616748) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329169461) (lf 1098969578946330662) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 11074084997) (lf 8523620417) (lf 5239505895649074839560) (lf 11074084997)) (node (lf 11745468587) (lf 774708756708950046) (lf 7969822192339821985828) (lf 11745468587)) (node (lf 614467) (lf 117658348077086) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 8855446067257749012544) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835723) (lf 3457327) (lf 9076626821371245559816) (lf 112711552835723)) (node (lf 62125695688749) (lf 1008906378532118582) (lf 7969876242132420296752) (lf 62125695688749)) (node (lf 128106595147973) (lf 131954818023496) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443580645) (lf 137997836746760) (lf 16443580645) (lf 16443580645))) (node (node (lf 10182836931262867980292) (lf 3375457) (lf 6789068429939049660430) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 1008923970718318659) (lf 9076861061328427384936) (lf 9002857884217955877012)) (node (lf 53331750395977) (lf 9372080982320913285148) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590605) (lf 792718756635082774) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12819095695) (lf 13087522846) (lf 7231952420594004721684) (lf 12819095695)) (node (lf 1564851) (lf 864790088797028368) (lf 1564851) (lf 1564851)) (node (lf 119311441748119) (lf 9372026947921477763116) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986667575) (lf 1130531061630828592) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 2617434119) (lf 3293443) (lf 7969633025762309292040) (lf 2617434119)) (node (lf 90673421238059478307602444) (lf 1144003926154002462) (lf 9076689887159191650340) (lf 90673421238059478307602444)) (node (lf 125908377247941) (lf 138550008840236) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376054863) (lf 9372081006510169096264) (lf 6376054863) (lf 6376054863))) (node (node (lf 43433863553039) (lf 3408193) (lf 1098953083654373384) (lf 43433863553039)) (node (lf 106114751783085) (lf 1080971125838446656) (lf 7305793459875714990136) (lf 106114751783085)) (node (lf 5302231115) (lf 117661971955796) (lf 5302231115) (lf 5302231115)) (node (lf 1908967) (lf 747682759690207244) (lf 1908967) (lf 1908967))) (node (node (lf 47830836371475) (lf 3391869) (lf 8560027918612425900046) (lf 47830836371475)) (node (lf 105015777091735) (lf 1144052854756982908) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839167571) (lf 9297978755151535980574) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262452797614) (lf 891802896575283236) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 1368227) (lf 13423370312) (lf 7969732112650693017622) (lf 1368227)) (node (lf 4094074909) (lf 1080969471201902608) (lf 4094074909) (lf 4094074909)) (node (lf 53332287348821) (lf 918829986730311726) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913369) (lf 1130533261190987832) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1140924421) (lf 3408145) (lf 6789140484234552836104) (lf 1140924421)) (node (lf 8707709976289488486564) (lf 1008913530458210348) (lf 792724799251415078) (lf 8707709976289488486564)) (node (lf 127008023060679) (lf 109963242962996) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321433) (lf 1144037459110920270) (lf 15101321433) (lf 15101321433))) (node (node (lf 783713206178758790) (lf 3293511) (lf 6051207673089068548108) (lf 783713206178758790)) (node (lf 16308920467) (lf 1135017070347386952) (lf 891820483728162884) (lf 16308920467)) (node (lf 100344827939109294114897932) (lf 7526983236581629083676) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789388489) (lf 738675560569667598) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 963870386419851410) (lf 86865915133968) (lf 7305739393590442262542) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 16912449552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632852) (lf 9371954882630858309662) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175177905) (lf 1130500274633703462) (lf 16175177905) (lf 16175177905))) (node (node (lf 100617059360903) (lf 16912769148) (lf 8707691947592964833302) (lf 100617059360903)) (node (lf 4362592311) (lf 963886874261880848) (lf 4362592311) (lf 4362592311)) (node (lf 123159866671304) (lf 7527172400960118521908) (lf 123159866671304) (lf 123159866671304)) (node (lf 13872483031964266987576) (lf 138001997496390) (lf 13872483031964266987576) (lf 13872483031964266987576)))))))
set_option maxRecDepth 524288 in
private def p39395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37c0fe54b98de610dc7b58f6707420e7c17a94b906c252ee3f09268a97301ac04784d100ca019c0058015297219fc0e181cd034e0f4c131829f05cd52e60eb81d50352069c0e183d30c36098c28780cca96f09dc06684eb0a16492401884528d5f002c00a86af24ca1acc13b92490a160332a5ac6a10ecd170e2e185bf0c5552ce1b39268a96310ec35c857308a950f63e887590d55176622284c12879175e2eb86190bb152be03b93bca95b15842ea54ab8f121b2c35554a98aea1152a53c43b00c2125c2d79499a92a52640b454a58d961644a1f476588861d92a51c1a128bd528621b81cca93f1ff43f9923d0666499aa4ec02f0056442aa4dc43d08fa059ca4cd48d11f9525e2d58cbaa92b1b642d7847c86fb1bb4035848c86f70dec1df837ca9271afc383487b92a621eaa48c00f001605eaa47c00b02f9121e2228486a91b2534445548b899e023a1a0c07109150cf61a083b706794e3e03b938ea913171424354878c2a183c20f882a830700ec0428015019905fe0c1801702fd52160ee804503dd1ede1ca8c7c8f671edc34987b2a907191428c548192c622de4a788b69c731e6c3ce8e38a8ff51fc66c8531199951fe2a4853d198951f611d8296a8f71b3c0fb458b8b1618aaa3cc097019151de3c487b0a8eb0d841ad83d2a2731c7c2a480b1227151ce093817c9cc714f42a885491cc551c60588d26a5331b5436b9298a8df049c0ab546d829a0ceaa35c70d0e9951a604b80cc8faf1e243da47d38fa61a6c3eb546783be0836377820ca8cb03e41208097050923464ab88d0a8c71efc3dd8ca0a8c309fc14382410195517e04b80caa8bb063c0c480ca8ac7158c3ca545b812e03daa2cc1e10482009aa2bc0190d55515636e9453887a11eaa28c43d00c611f2a27c2f507a551360258152a897077c37586aa980704bc2df856c978f1bac034820897670a2c5d94bc598062f1c3cc8bc498071e6c3ce8c02a893256c4355447a86a245aa22c8f712b221a29f9c01727e5510e25b849d1d75510611f82b49e6f3f841868f369243255c490543f8886132ca1ec04108d550ee36f8702a8733a34602853b1ced25561c58c9e90c321844aa54378876114a23bc43d08ed50d64ac88f6a867185c3148510a863019c043542f96f22db40b18b648f17202c3c5542d88761acc2548452a8571d8411f83d284cb09941e9478b8f1618aaa14c23f013a03d2a13c7ab10395096093815281a7137c31884f6819f033c00680d2a847151c08b54218c96115c288541f901219c43e5882aa83b061c20680e7036d207e3d387a10d5513fe40484190cda20ac37383ef0c8e207c386940e89f313e430284fea83716d4a0cd38b11395056a0a882d1d29505e6788cf3282b20bc67a541399e233cc4248caca823194440f540f900e207440f87890d8a1aaa0aac155001e056a003c007000a13bc05b540d83ba00fc366833103e9023e047800b0119502e033808ca813012c23348598012216442b54078e2613a2247c075088a173c376848ea80b1b04232540383be0d8c105540183be1bc410453ff8b2a17e22cbc1df041516262c485970c554ff633b81d2a7f7077c3728208a7f31afc38153f783764fd60be93f3803a03da9f8c1d50c9207329f7c3670fa94fb617e83d2a7d7192c28a53e985ea0dda9f3c04b02ad4f962e3848ea7c7077c10453e1824e06029efc44303ba013401353dd8ac218aa9edc4bf279d4f664ad8884a7af1b3c0268468a7ab077c10253d3837603ea9e8c7890fa94f3e37193c8a79b04a41e953c183764f02051c18f01450a86150829b07a524be4a6892ea797027c07b4489888a12229e4c44509154ef622293bca78f19743338dae9b83210c6e053b3882a10e244cd3b311314f1629193c390c6227a9e0c0f7003a05ea9dfc70d0eb94ef6378848aa7771bbc10553b9824e05ea9dbcc35038e30629dac19103ad244648893b392d624fa9d8c6a10f614ebe32585a0a75b1bb49d5c445091d4ea60e481cb181d4e9e22286f1091d4e960ef86f104194e8e1f58438a74315842d25387a70e311a9cfc8ef10eb254c43a539d92d624429cdc94d110d252e4a9894aa7331e243d748cd8c8a1442433c86711994e5e323939587ea4e4e403881ea723256c476538f8de2082a9c6c93f124f25ac4934913911e2502431c863122522d64b088b4a71721844955389988e32cc9c3c1c518554e161f59370a70723244ab8890a703062c0c780f6a6ff1be40f39230a6fb1c343a4470b8dce1d72384c7090d1e1c2a9bdc69b0d421d729bcc68f0d221d724b2c86512c94dde37387d0a6eb07840f183d2a6e71814441852710ce24529b8c23f05054dbe273862aa6db201c1fc874510414dae00680f6a6d30ffc452536781aa4d964318881022d4d8e46f888f92c2223a463c8df12c2231a9b0c447089218aa9afc7890f654d762f0855f0afd4d6e18e9356a6b30bd49abc23f07e20f4a9aac1850c82066a6e3c40107fe371a452c2f306a51d96365846a8ec7256445240fd8ec61a643b240fb81f6005407e48e790ce239a461c867118525be14b896f117f253c45f48bb92d622ea9a9c127004d4d462b085a292bf25844af534f80ca03da9a6c8dd269725ac44c48a1928a22824b4c96b12d121964328894a6930614056819d268f045c9a2c88f12c221fa9a1c4e50a1d) (ReplayFast.packedGroup 6 0x11540b488eb055725644444159a4c60564a7f86e305561ab4a90951d0e0554fe10e921aaa37110c023951aa9d3164c2ca94e9249154f62e4836702fd547e19985950f6953fea7f921b043a48f492a951f2a6754cc916553b86ce0e7aa99c437073e0e847b58f670d6b0d7c20d93590d6953fe92a94ff2a3f015c1178219020e043491e921b22b6442c0ef86e52806082c8ee83652a3e49a2a86c4372a1a06840e683a1073e1074a75c32b063e0f4a36dd15b0202442a155c2ab2216043408094eb245a456c90d821d247a10dc154953686bf10dca9b42ab80fe01f4155921b043a086491e922d06be54cca9d9261243649a436d9521249210ec0ec8437073e0d0ca9b828903fa229c4ad88ed08aa15bca58857524ce46c40d0833302a954ee26195398f021c22a9bc78105d954d60d080caaa670aac90d8219245a087491e8f6b1ece10dc3c082ef073e54be1ad8361299d54461549510a9470d0c1cf435f855601f492a921b043248b410e923d086e3dac7b383a1073e0bd4a97953306be528aa99d269068610f48ee837f0b5e525420e88fd039a25340d0888b236254c608f8168aa5f087491e839f07420bd410c922d1ed63d9c1b094a3a99e1ad63c082ee855753fc37281df04160d0c104841b00fa3dac7b3822f05b2041c91e915b28060d941ac80970556477493483d30866547c92a84452a5e498435a85ad11d625644448169023a047ca518026aa5f130c651551f8dca077c10583432a3e16bc47e894d111605ac0d7945aaa5b06840e6552b837603daa75c10d020248b48ad93fb85464fea35ac6e3088a498435a94eaaa531a7434f8026a7eb10f423e85a727e9549ea5f88feaa3f10f4a4a91dd0376516aa8dc50b08d1540e28485030c5553e636094f8aa0317240c054a3808646c235ac03108760434885845308aa13ac2ba91b10086041ca51915a82b3498c0ac95032a02486c10c922d102e49a43568f6b24ca1ad435b92672492543c34d951b2a3d54961a194b8aa3f1f8c930551b888613242c887b5280a1ebc1fa9410aa07540490d8219245a1ab4370950eaa031ab40ef86e504161c0c38383432a0649a4a80923d28064774a8d951da4921adc3be9264aa37132425f926110de4952a81c6e503be082c1b29501247953a635c926686e31e341e9436b86d60dc41e9415982b2498aa73c0532a3521be36c950282b3056440bc6df10dd09963a3874b102e0992437c6bd0efa1c0a0acc86f0dc6539ca74815924360864916926924c21e0438186bf0fbe499a0acc86f29ce53a4934952124924984371844524ca077c10582092a3e0d0c20d923d28060d648ee85ad02b153a6a90924900624984a8e921b00aa087491e951929d1548e4358082aa3b1b8c0ef951d0415548637184bf03571b04383415980a63dac7b3843b0062020c435886912b6256447688892962114c22a816924ce13cc2b78575023a442c8d880430666009c0ac809903560f4aa8fc22f29fd54761b29516aa3700c4a589519a892020aa8bd23d2a2b1fec93054e7a9ce21baa89c04b28dd21be92a9501247a1b7c43755058b3a0ccc3da486faa0a486c10c922d0dba21bc93094b90686015ca8191dd06ce49a4a4f88f712b221a4041803124921b04a87550380ae10f42d5950308f9544604b80f8aa1b010c0d0809904c60322437d4dd2a0a486c36e8057010621bc49e88ab2a1a52e2a87c7810e0554360ec834303fa0a243c087032a171a443b05509a216010ca83c1a102a5541602b843d03be1b94a01820b23ba0d0c1b29269292a16bca81c8f711fa25644a688691116020c0028168aa030874117921b29ff4a6491654fd8e1a1d2aa7dc6bd0e0553e625f8700a9ef0d9410554f58e1a1d82a79c77d0dbe1d82a6dc44329b553963c494e4a9e31df43b054e9887600c422a94b10aea53a49338333236153be447889aa9db091c1e954eba49212fc2455449a89223b2a74c03108aa52c42b792670d7e1f5aa73c6e3088a130c24554df8bf217f42b784c929bd536e02594daa9cb1ed42b7859129bd538e3729402a9c315bc2c994df88aa492207fc165001206bc04880e301fe456aa6ec029006200b48d892490b26110c36094db899211aaa68c1a100865092a4fc43d0db216a423e5299854a4fea0b0c161009e5344842806b00ce01a4032925523ba486c94c915b293e5366248808ea93f076421e821f043648f49168437011e132c93085ab08fa23fc47e893d129a22ac445839f07420d0ca4f81fd2362036c08f8164a9af132c04754d19ed63d9c11a82330442534491e54d58342002c00b94d38b26054aa61c7ed24cd05860b094c3247a42147b58f6704660884a68d22d243610dc037915b02020e7c88581ff06ba0d6417394cf84e6098c1e954cda72223e2a61c235210905869248161006e00d48d894c32215532e46d8900a993002c00b94c78b2a53161998156a98701a490d81d900d6495424b806522b64a6421d804f0016005c00a81a10196054c275856f089e23cc475893d12b222ac47b945301be07f410f821b068648f491694b9886e0e7a0b0d24900d6495424b806522b601a490d806723ba4a64932804f043e086c91e922d02c252e488554c18dce1f52a5fc93d115552f630d850e82c3076421d809309e6114c47988eb127a2564455885511ee0024a29847d02c2)) (q (ReplayFast.packedGroup 6 0x162e2cc858a88ab10ec22a555f8b9252eaaaec3f507a50836152820ca96f0d9437787d5040e1e441508431073d1abe37394f4841b01cc0ef837304190586245922d210a023400a86af296e0582aadc21f243555660d08150a71f077c9c755578b5611f2245c48b2109550e02a954303be486a495c5b10c1a24ac4ab8934aaab1f84046554380aa014c90d91dd271f0d8c9c7553f8ff20232a9bc071275554163c486cb2a0953de37794f6a7cb111437893e4aa3b115c2fc54e984d60f4aa6fc077274d498e33985da891708cc046d26329be1b8c222808d092253a42459084a9d353a4a8e45878b0e18aaa99c44500ea173c246551da4c6537c3718445011a1244a8e921aaa57192c2d1448b80d6122aa8ec0770915545636f87810e0953e621381cca9bf537c84294d90119537e93194df0dca486ca74d4f929d1543e0d7817c90ef256443b54f9a4c602342489538a9d3086491641258d820492a6fd25524c6023424c92490d8223faa6ec00d2a55536e9248041010d23fe2488706824b164ca6d40b592d6234c1d9408da4c6023405a88ff00e2456c035908500ea477403b921b0dc6013ca6e9261043248b4a90924929be1204a749269069e16b4a87843b1ed63d9c356812529fe04048d8950d221553a63c08f6b1ece1c0c34981250faa04041ad83612216533ca73c43705dd537ea4987ef24cd537626182192a7248b247fc077243601ac842821d24790a7637194f8816b0234027926324aa10f405a829d00ce01a48ee921b0dba5374a4592610b5611f447f893d1156076421b839f068607f41449536a9bb01a490d806522b648b4145804f00ce477436e81d9087a002c00a948b24c216ac23e88f911fe256c49e88ed110a22ac0fe8343069e0e7493483030dc2547492493ef23620ccc93394b10ae61ae401a844f2216527e2759534a7df047c2ba8037028521be14f83d2853b498c14e808c86bf1a64381429d853a01b48ad925510de486c84280b5009e4fbc9308219245a10dc1cf835f293d4fbe92a94dd27de020c0839532a7df537436e843d1ed621ac438895b11b623b4480847d0b4e1b7c10c922d0f021c0c35686930d224de4a6f87610cda0a9c9f7882aa9c307641a1952f072e07f414482e6853b477492a886f24361b740ec9085016a10f4027829d24d252541a788ff043224f491688ab03fa0d7e144835e853b02d4842886f243601e47b58f67043248b421b83a1073e0d841ad953701e60a740e683f307a552663c487ce915f06bc07d486fa10a01cc8ee88af24c201bc8ad80b50dca49540278019293216ac7b58f67046e46c4437839d073e081c18f832b082a0ab41e9486f86860d944379268915f02d4a6e806f22b601cc8ee86e524aa013c00c88af2933041c9168437073e07fc1af48af887a3dac7b3808310e2236c480949524d20d941ce839f040e0fa420a82ad07a60c7c17c91b10faa169c11bc02d023e526404140b5816a48f4a459514816b49548429517247a02d4039953e816b48f410e921b00de456c37291dd009e00640058017002a3d9c11b80b5020e0404916910b034253540a88153019603242c7859504e609dc19c850f077e0bd430d820703860b7c0e640b5a9ba10f4041886b12b623b4439834902a606440d0910b012602d405b824b09d62dc4264924909e649941b5c6bd0e1a1df43a54349a9d2538211bc06f22b648f4a6e843d009e46c408f82370106041c080922d22160d2400c8f6b1ece1b943c082a505da0ba4103843504c60daa11bd1b1023e01bc8ad86e5247a10f40278019003621ac438895b11b623b44428901292a49a445784c9249252642d382370ade11540a183110d5a1adc93392650f1252fe38686aaa93321a44ac888910e2236c480886b12b6215c21e847d02ce11e434580e3001122be3729493115d4fd63508760869349a418cc5af0692526211bd1b1046e499c35c857908a908de35f87890f6a1ebc3ea82f507ea0cda0acc0db02d5049636086bf2492539c933408da4c60564842955306320564842926324aa10f4a5f948b011a021493084cd001e00a401e803b249246c48858575024a538c11b921b00c61b749fa847d245a23e44ad88ed08a2115427986ad24ca1e0ca1d412582b2421493194bf011a1334924948b024952feaa1923ca7eb1b7403181d9001a003c01d910b0206456c0dd80f502f64fd41448343297e23faaa1d54301190c660ac908524c60c64aa9c4450dc6131c245554583be4e3aa65c03d010d52ce1f5827c915f46c491e9267067a0c4463f4319a4c60564842954524aa023426784cd24c249240928085001e00f48d8857516ee08dc5bc85610b4219343218b7f10862dea11bc5a70b5252cc0c04125a4c205648429255087a477403085ab024a076436e847d11f2256c4768857110a0214014803d007646c4885811f0aea00240a080ab08a1049692a926123ba16ac030926302b20e0421e921b03be1b94105834306ca49a42eb949511fa08dc3ef894d115e499c445894f02d2232c092811f063246c41998c84a93f1b740ec834306ce07f493488ad2996527a235c44308d55546a2980ed10f623eaa5fd4bf03f9553e3708702aa9b0f1c15a554b807a0212aa4c7030ea21aaaaa3c03b0109551691e8b712a87133ca8a554187720ad2a8ec4cd035553fe01b8575023e) (q (ReplayFast.packedGroup 6 0x2448ee828100b2456c03092550de20d2403481df05460822140c14124c9059614083b9050d0506002809100d20504930834d02ca02aa1a6c00502824984048806923ba018492a81658de213149e441418122001442b92690fce0232070c4c12791024600291dd2436114c04891b1007a017c055809580d60212048c05f015600141be84c1249210ec248910b24c20e0404686d703b23da47b2811f0aea50c401b88f311d623c449e8959129a22ac42a8889110e00249f781410122456c04a834d03fa03840b2434d87be0d2c1a683b311a625ac46287f30629024602f80ab000a0df426092490876047c01b81d9011a442c9308491286223ac4ac88550012024444488f3127a22ac03586d7127207f40b28289035e03d249cc05f015600141be84c12492442c930808d092250c4478894d110e4fbc18183431272086c9164939886e0e62445c60d0766222c49c437d800a017c055806b06fa0d3c93486ed27910df602f910b24c202ac1be800500d60234a65808b23620104924843b0d6612b4a7f510b800a017c88554a7811e00121bec44506fa0012a52c06b010d114e229921a86fb169c2d6837d24d149969329516a93b024c0765431806e52a29ddc1a126bf05449acc01d01914996002910b815613140474f6b8dd24f227b3d4cd28a523b6042804109a122be363951a915b0bb49ab82ee91530bb417788a788364d6244ac8950766222e4a288d882c301a40ef8bc70dd60ab415881608157023405587f724c1215e03494f6815702ac046953f247a555493488572985221646d88ac90af001401e859506661e24a63815526be547c012802307f619543478691281d11ee21081d488a7023410f923c8863139c28a420b807a038a0b0c20b027f0d641e940ab811a1fdc05540e380ce0212055c00529b2058493093bb243646c40469255293a4774a61808d043648b4a928005294a492401b811f03b2023436a843d294e49a4a5c835b06c202ac0fe88a7115a22a44ad88db129a215c480888b001211ec0b28091035e038c9a7915a8157076405540ff80ca021400680f88157023400294a52492047ca539269006e1acc36a843d1ed63d9c37380ab074210c41e9871501fe514c47c895b11da114ca72910b0d8a4992055c08d023e529c93486e7006e1acc36a843d000a3dac7b38303065a0f4c38a80ff28a623e44ad88ed10ae22142298009027e13ac05588ae81ff0a2404686b3000a1d843bf92652216114c475895910aa222400480ff01ca50c2885c0051ed63d9c27584f3115f22bc885549da4c20234a5b808d2abe5272a5bc367297552769b58004a86301948ad53f78082132ca18536b80ce4daa9f3c069046d4eee002806924aa02349dd8491092e536a9ddc16123624954002806929ee49a40ef843d2776477408f956aa777001403494b6a6d706040078084a10b1b9ca5f48f780d202120b0c161247a0234aad808d000a495424b924900821244245c0690115058691e808d2ab6058424591dc915f533c0c1437383be0dcc9dd448b891648b400280670db7077c15286eb0411122e046823124790c6603393f682c348f48d89255000a047c18c92690db6486c034816109151b6e10f808c82c3077c3778160863310f418c448ba47a02341a4c231245908169b580848347216447c4005811a421411a923d000a015caa19254800b421404682212436001403b848b245a077c3788161854a0822002c005011a42140d18221243608d491e848b245a058403985d702d70a94ab04161811a4214110921b046a48f4a7b94b70bad001604690850442486c11a923d29921b6c8d8808d24aa1b5421e9085094a068c2d3847d11ee256443488f912b623b40028161010600c4a4e94d52491001604692550daa10f484284a50346169c23e88fd129a222c110921b03be05ac002956882d7421404686db2362495436a843d094a068c2d3847d11fa253444588f712b221a447c895b11da088490d848b245a0d249f38083023a05ac8ad81012a1105ae2d381df054608141a188af02d5058604690850442058490d46dba10a0234110921b046a48f436d94c9a3ba01cca5bc6eb28051b6e842802d011a495436a843d094a068c2d3847d11ee256443488f912b623b4110921b023e020c9f38161801601bc0b086daa7cf023492a86d5087a421425281a30b4e11f447e894d111605a41a18221243608de0ef95668347023484282212436077c11a923d03460d8c0399566834702348429255094a1bcc8ee823703450c7e1b2839e846f02348ee82372362421411a923d2ada532493380170442486c245922d1ed63d9ca5b859327ce0c7c19582a12ac21f74934556183be0d943778206a96f421404691dd24aa129437984d5197652dc2d7926883475584930415b8656068c0ad556da10a023411a923d0442486ca7b955524d108de92a956d046e52dc9344237811a4214110921b00de456c00584a5087a52542d788f9046e256c08088ed02c2442aa5bc08d210a088490d81df046a48f4245922d1ed63d9ca5b556da10a047c0469255094a10f4110921b03be08d491e94f724d255aea4a85af11fa2534445956982d20d0cab3c6eb041553de0ef94f6a9131bb4a44491f92c2247aa54c43b0d6652a2ab2c3432a89558e9b1842aaac31364a4b5557887a555a2ccc27705dd) (ReplayFast.packedGroup 6 0x76402d957f098a49648849427012600d4a6a93bb1156047410f8007030248ec01e8367298e497c3ee925caaff526c92b54c3aafe1314a61557fa4ae1304925557d8ffa48520a0c03509de52c4228814122c555ee36e80672362038c877800f005200f42778181227a0d0c2ba845111d61d8c0fe82890dbe1e043b094f505da0ba438a84350509442e88594470aa955e603391b101c644040078029020a05f40d78194aaef06840a980c90ade09dc22786b724d955d608280b6aae71e04a1d55719ec22fdaab7d1a5006e15d422884eb09da060c13b91e2a9571e0417681c92955495687f9255234955b604784cd099e492c002851d294a543c8ec54a580ce46c40719107001e024ca52817caad716aca9855698d7e553aab3c6450d05557e20f83d2aab713b435b844f286e15bc01b9507236955563bf82ee816f024c01a84ef01d602dc2aa81af0322550e33b81ce90eb00dc8d240e98126498401a84ef11d623bc43b887501d202e4144824b05cd0a1e02d828729fe4eeaa9fd1d923c650b413b84eb030554ce93080332359549627584ed030609dc92d53bb8876016c0ec93ba850f024c1439260aa3f16ac66a551b8c8e2062455c05b03b206bc073817d02fe04741a1885f115607f20acc34716f205640fe551780ce51caa87c5ab17ed5426aa390eea9ff057c5bc54e58666167aa6ac43b0126498401a94d511d5538e035949aa9b710ec082809309de5354a6d54dd84ee490aa6dc8eb08a1535643b885501d60474a8754cd8ff6489aa64c1af068650baa62c5ab16f1530e2659246a97f17945bc54bb83420552a5bc15f10b152ae33d8b7aa953191428754a789d613b4066827724d952960d780eaa9371ba49d553bb812600d49dd5407a4824414a039238a92f48c491494072205051e0a38132a4c300d49305495926e4592a3dc6b908a951561da837ea87b14745ba54318f220cfaa13c6d70dba4962a0fc6e10e0d507602094a4a3cb1b0435f91d923ca00dca5851e7a3be16a48f35411a3a6478410d91d4980b0bdc0994bd197a2058c602496b92d6490490a821b244d4eee9dd9260a81300d436a9261299a11f2a03c03524c21b547b3540580d21b6aa01d0ff23c2476c8ec86d50a3a017401a8f6724c14fee48d88eea7af228c3064f61a1fe16ac8864f5d8b3a1d92445c06b09111c163ea87cf083a147e33a81c28a3719b4341428f89ce028a146cf5f1ec618aa0cac05d0a3a440490b937b012603ac43c887b272223ec0c9d4370d0a514a091c77d0e09048608581052205001e28e851b0a3e49647ae8f612212491c8d79219012610ec93081d900b623ac477885510ee21d40918121000e03a40ca8193051a0a3c44553c18db6454a9ddc85511d548f691e923a850f0a1c07553a580ba486c47d887b01d603bc049828b22054e6e92c9219043648aa9bdd10109de485a9b6d23909de44129b4c09b0a063da29a4c5e5197549a636a9452a4cf1b543bc945324cb511c2ac526189de50b292ac0330aea13bc22852498066216291ed22b04624962916d37b0f9d25ae4b59231042e487a4b5c21f0462484a4b0c6eb27c5256e1a1817e80134e6c004448d8de212324acc6e309190996362826492af1b9ca1e495380c2526a4a8c3e32691253e02193ba9293128ca4b494580da4f0249ec065010924ee22194aa926f10f4a4a4935900e509a069c52d01a524ce9d493b6833706140cd41b1830e06c20dbc187036d20564008814833b06140ce419f830a067a0cbc185032d06660c28198889f10ec227445188761142486c38326d106e60c381b8836b061c0da41b3830e06ca0fec1d903f911f621e847c904b200c4124479887a11e2474c4ad2861228e47488a2912f23a444b488391d2220a46dc945121921c646d887090bf24f442f490b929e242a481c94f120522064a788809193255c46448d592c2235242ec96110b9241e4b089068f0f25ac3c348d792d6235a467c96b119d08f64a9823c9237254c48d487392b621ca42ac95910a91e1e4a887868d1b2524346460d92761832498c9350c19236649b860c91af24c430648d5926618321d9c8d9076522c646b83b290bb23541d9423d916208f2004c85d0011216e42d800890ab2154004485f90be002290dc6dd00c61474a2951dd8dd2121a8d8c0672a8d0d062228340a2b70774a3d4bc783be2f1a2b1c80b0ac5300e2248c02a217018ca2a4f69888e501a7b2c80728212536333941c9273110ca0448f388865012478c073280504ce0c681328f2b202c3ca424983c20922415c8091055081e0ef820689d3111c27441ad831206b20fbc1dd03ed07d60ee81f483e307740f841f383ba07ca233c44308cd11b6221846c903b201c40e481b900e206a40cc80710311236222848c8603078c180456d889215b20f7c1dd03dd070e0c581c29043201c4104469888611a2232c44308c90dce039837291a71bb4a99488980e6538a443c06f27f5166e20f941e88a701dc9d2437d88864f5a1a6c65126d902ae02e806322a102461e383c106ed02361ce83e9073d0016046925501560014048806700ba456ca6e8084869315842e841a5834a166ca12428790ee23aa046c08d294d0a060d780ee811b00142629261012202343fe87e70fe648f493492670b9e1bb4104c36727a105062b794c4812302340a0923d000a)))) (q (q (ReplayFast.packedGroup 6 0x440c0d7809328e605f48d4811d249102de05b80ee8deb001c0478491000a538c915810b2736133c2669257248e205c92d84ed0ee61adca5f855b12324e4422785e116f11ad635b8093006a094405c939f286d05060858b7481af4de4a1d40b7835e256c0fe4007811e124400280071dfe3c048a880d722b202ac36e814122ba133c265915f22ae1fe48aa843707420e7c35a9141016e1bd4a86913d006e50b44758763286a5384a4a46f5a28210dc1cf834307420bd436e8f011dfe43bc930940911d616bc3b1916503fa1b9c1b08289115a0b9c3bf87ed07e20a148b1871506661d9c41381c3039a4fc40d640b789de02dc87746b5886e54ec3f091648283023c06b91590dba3c0477f8491000a1fec8aa843707420c0c35a84cd22ae55ec8a085ab08fa23e49c893d927de44f401e950d010a43bc00b81408d6b1fdc8af40d7898a131c035915d22be1f9c9d69164816f13ac276818304ee4582003c08f0922001400384cf098e133405b9219243a485c21e851d00ba55e48e985ab08f223e447d88fd272221cc43d891b291a55d4880803b2a8e005400b8b7901ae469c0d0953502a60324275856f04ee113c35b922081af047c01b816713da035c42c40e58b56474a05bc08f000e133426384cf0922001402d80b724ae492c21e851d0dba486c47c88fb12024e44439887b12362214aba910d0076551c8d88015002e477ca5380e50d6a55dc8d946b5a722016c0ec811f006e2164a1b80d90d6e07f493683470f0609dca73923e81cb486c47d851d1236442c4268556816f023c26684cf0922001435a851d243623e447d88fd12024e4448d948d110a02dc08280e511561bd401e8085002a005c4a9876919aa17947b0949f0aa5254e002921b1202221447e948d11f24e4436e805b12a63c740d095350192054c27582770ade192c227850f0d6e18a431391e32a1a05649214f1d80b63b7476d90ff02b23cec88249538bc216ac7b091e72a6a1b8427587030d5a113a37ad21b11f24e4408288ab11f6246c28e86f50ed21e0c33d855309da46dc8f185ab01d11bd636e921b11f24e444808885020a22ac47e948d00b61bd44a9956f02b203a48d58f1f1e3a3cee21b839f11520e824a9c105243623e49c8925501d243ea455d1b101c600a4a5891130d7e55ca072c6dd00b63d6c7ac9107236247642d58159247210dca86839f235a0d0ca9840b780b61ad4002851d011e124490d88f9272223ec48d887b10e6133cab680b7115652fc88584eb2ae200ecaa380e5002a54d2072c08f099e124407248ab80b6019c071800f02fa06bc07782892955215633b85512871039600280e50ab21da45fb86f58b56479c8d286e123ca1c0a35ac08f098e3d7c7b187fb247610dc1cf86b5074103a636e843d00b6076408f803710b2035c4a940e58bca2fda003c08f09220014003851d00ba03947a68f4f243e1b54a2988f911f623f4439887b12365234074921d0996485c359957522021dd43fc87e12222485491284eb086e0e7ca9781828daf469c143c56f006e1152074d21f08de17743f387f324ba13449129223086e0e7ca82953b0686469cab591d281cb0174002851d011e124490d88f911f64e44439887b12360394074926b09964934aba910f0076551c00a80172ab649cc13b8183019213ac0d091b5006e11442b785f90cee072c2a9876905dd03a624880052436240444288f927221b7402e851d08de03a41438437073e0e841a181fd0df21bd414482ed05ce1b5c42a84d1115600ec13b8f3b22221f847b7511191f6246c47c9391089e154c2b786770bf13dbe27584ed28ba49e47bb94e09e773d6c7ac94e10fc2494a455c43700ba486c48088850dba0e7c1a181fd05120bb41d088fb123621ec47c88730a3a22ac1998f3b2aea1fb48894f3b8fda4942455d21b11f6246c43d88f910e64e440ec805d0a3a21d4aba90fb006e1dfca1684ed222121d69c8805d087a46b4883811f012654cc42c485587e2110c02084cb010a3db47b780190efe1fb43f0926f24e21e2436594e10dce0a1438a86aa8daf12448ef8f3b1e72132c8ec94032a1a21d445542878922486c47c939100ba147410f923f0996501c91c803b2a8e1acc00b8287285a113c01b856f2a0e46aa143c4eb09da53740c140e9a436240444288fb123621ec36e81d900ba147403391b101c6003c0208181068607f437c821f0512501c21b836705da03a408287e1222903a607180412362019ca5294d50aae13b43bf911081cb023c24880052436240444288fd291a1b7402e851d08de1774268804101c61fdc7b98f7123c216ac0ac9241086e0e7c5fb8343020a54c4887950d2369001e00394e32431001e002808f284e001c0729259098a49aa072d4c300b60a1ca6384c51ebe3d8c8ed87f9247610dca5180e5235e54348848105277653fc07440e58dae10ec02d81d9023e00dc9dd91092a4a50b4475876310aa03940fe54c7a9c6495a143d4c30922531c2628f5f1ec6476c3fc923b086e528ca9f91af2a1a0a1c884553f8dae10ec02d81d9023e00dc9dd91092a4a50b447588ef0ec6215448d81fd0df203642ab54c7a3be495c0359547221a0a1e0828286800f46c40038105221a131488454278fee538c92c525da43e55f490e48abaa7e13b4a164007800e4864262921c800f530c21d844b00ce) (q (ReplayFast.packedGroup 6 0x1a4aa3405b8d9e07ca02cc281267a536402c91d10d12468c36b933f00b6019c2c39317006e15d404784c726724cb490d88f92722115422886ad0d7613bc93c913b007e1f9e13781f280b71b5c99f921100b64cb4388c06b2aa5016e02c91d105024cf4a6c86892346016c36e81210b5623f4a46953106860d1ca5c92fc8daf0a0499e821f042a4bf493c940d0fe64d020d1c11f012600cc21e81a302410a06a6c8689234601648e8808f099613142679317265a4ce499f8037243623e49c8942d24c213ac89d818304de085493c405985024cb40358059267a1314a654281807a23dc955808f00b24cf42659317099e4cfc99c86892346017436a84910a3a514c47c939124c244ec01e821f25fa085493c826f065e07ba02cc03d00b2038c9084059807a23dc9558059265a01ac04384c705024cfa358c28505cd016601e88f725561b74358808f092204844808885086e1a248d18059294607f414482ed0f021fdc99f46b18bba057423785d70b564aac97e837b068e3262344c065010a019400682a901f1163e03281608b0f010426680888a3300740ab4513aa8e44ea140c21524f2058601f808482b7144c309851882830acc9ea40ef85662582003c58f0b0d000e0778003000e01a40028085007643bc08893c082430184aab40ef8006001c047849101de4564090914100c205048ae85ab02b6215c8b2893711fa52347808eff00d21bac0b08597068654c489e832b08660e820adc003028245743fd9154828300140478007000603bc8ac8121228201840348491099e132c8af91570282455442b91650b5e5024a8441418006023c267915f000e501411891528243000c0779159000e023c1b99165024245742d48b78824301a4267915f0dd650142cb915306c608c48aa4003800e01a40029547024227b4003800300d2551c04784cd098e12440029247221213bc94c922b0d6a205c92d40b78b56475a001c00700d2023c2488005016e147402e814110ae551c0019277221e1b64082945311f621ec14091e10b5e2fda001c00700d2551c0028003024350140904003800a02dc28e805d011e124436a945311f6246c43d88f92722050400380692a8e11bc14087110996500c36b85590cee056c2fc856f178e0a243f380ed000611520adc0692a8e1a2435886b324a23d6c7ac887502c200f42ca815a8daf01a4aa386db0dad1c46034846f11d91b5e3bc9103178e024c14480ec889f1c4404c4141800a256c0478491000e01a405b86d70996113c002851d028248c279dc41308713c7601a84ef0325245e45b88b08327155c48c8917272250d40c9444f80ba147436a945311f6246c78e844f0216155c118954726d93c763bc844e93db50f4002495ba80a001a4a9c2f5066d22ae37793e2816f001c04786d70bba131405b88ab10ae1f8492f48ab811e1b5c2628007280a48f23f3d1d9220e0164a4e46f5848e1aaa36bc00700d2023c07788ec85030d8c9ea817f05120a02227d2310ff2489a143d44728a506562ce846c81df001c03493a681d31c5404cc099049102de05b9259099e495a05bc4c5098e49aa003c08f000e02dc8a8915301d202dc0039153000a065408890ef236245048a8808f01de456436e80ab092216ac23e8901110a0a1c8af82c303fa0d0c1a791650dc24f443f79162850f02dc8a880070436454a0cac0b722a2023c0039153032a03a68ae84cf01d1065605b9151000a023c00380ef22b202ac8a984910ef6086c8af84cd22ae19ec36f86dd042e45540ca847d11f6246c2ad84ed102e45820cac5ab0b5245048b2806706ce02341ce87d527a24f84a1841598bca33aa08ec6e7245903be8a984c701d3086c8af40b7800e023c24880050dea147402e80b72426042c074921d099e132c90f92170daa1de4359945311f223ec9c8887310f6246c07785590aae00ecaa3867709d600542fc95350dad03a60028007016e484c08586f50a3a023c074950f23a503be90b810b22024dec04980350aae02e415f80ec81d3042c2488067236203bc26680e9243d03be880805d0a3a485c9bd8035032a06bca3991a70aea536c228868b1ecd03a6085805d0a3a1b543bc945311f6246c33d8558816f1bd402e80050a3a023c24886dd243623ec480887b110a0a1c26780e902160a2c07781fd016e0474a6491de823b1bd40478491000a486c07488fb1236042c28e94bf0ef61562074c08f050e133426784910dea001490d8901110a23f4a4688f927221b7402e8007023a48bc91491d50b561f9c09080e902b200ecaa391a9244e005400b81a12a6a05440a984eb066615bc91a86b9089d1f9e37a8007000a023c248811d23aa0a1c267922f0b5614745fb4287811e124437a80052436240444288fb10f61b7402e851d000e0a1c085828b01de07f405b94c928210a1e04784910dea001490d8901110a23e49c886dd03b2017428e843d000e48c408e9411043e489c14381210076551c00a951f245e132c91486b30df244442759535019646a401b811f08aa21642b780d90bf207f40e594a2850f001c04784910dea001490d923100ba23ec48d88f9272214743f3922f099648a4a4b86b30076551c00a86f92222156427586772a6a17e414391a88fcf001c04784910dea001408e94110a3a547a08ed21b11f2076402e851d087a019c8d88121274a) (ReplayFast.packedGroup 6 0x9aa6dc5d70bb615842ff54d58886111c28754cb8c624deaa64c7330e4e1aaaa63c7a30f521aaaa62c69b0d1e1ed2a61c4db09a61b8c9d549478c6a52da441c883128d046e1678081023552fe3658f5d08d652e606181ac84bf188430d85d484b3097c1d38258a96f0f8c056819ca9634c2c86d8499263552ae24984ab2165529e1fd881c8adf15bc315539b8caa4e6aa4fc3d90576527a939d08b24e6088491054a58ce220aaa4fc23b04b552762af88d6a92f242c44f549585e606e2a3dc647272525be4b78824a88b1bbc10354398ad204caa18c3ef272550b630885d4a84f01bc9ea542391920c529bfc6c903e5230e14b88c30a4d0b46168937ea82307fc1ce54078f1e15b2a01c79123b14fd607381b8a7df4f6414b53e18d9207c272fc8031002397a9ecc8a111814f061d88314a77722ec14b53a78d9a1b2441053a584760afc12d539f8e4218f440a539b87f64e4a9bdc4df09f54db636294fca6a71cdc39586aaa6831be41a181fb071a4bf494752dd8c8e0fe4336841f272620ac39792dca62f0fe498b533f8c36145299ec6c708d5219e4338924a673188428a41b98812198c0b187bf03720d4c996c8d111394c5e323926ca5fb1bac10352dd8dce503a955c21325054a6644b8924a4f309f436481f4a4e315842e9435183f60d42937c4df0a4d49b639d9392a4cf4f0c29348b185e607ec45888bf0525497e37387cea4bb1bb4243525b867e495e1e3827ea4ab0f0413f460b8c1613ea929d4c10dce4fd2928c9210af516162c2862a86170bcc05a425d86160972925d24709ed492609e819e922b1b9410348c391862452923c90b112548f6274862aa45b01240f7522590c6148a90bc6c303e1484603a8488a3cf02c406d82bd036e508c8f2c881113d478e5ba8b6901ce2d928efc06d26a5476e3da87af05ea55728ecc1290601474e8d283d2a3a30a5c45f88b0a36f109433a882aa36b19b441550eb80e23daa158c57928f50166158805921d603bc9558213236a49e2077c06f01dd46d602c90eb0442086499f92dd23671b0cab951af8d364fd28d6c6cd03e14586367804d03e5144e02281f28563016487582b12556144c110933ea27b1b3c8b0451385624aac02c90eb0a26084c93c45138d86144cab992dc8a270ac49558059043243aa158c05921d6144c96e82b1227a4cfc1129279234f1b0ca1d5115809244528d1c3d322bb1e3418048758d9e013443a513d80b243ac28992dd0562468c083877716f944ee66c852d19e143ee49485b0a07b011c23348ed8d9e0134236456f81363da2158c76900b243ac8d1851325ba1bac87d933f2672469c97e856f27c61d5c158822524f10ac681e903b0dd6165c1ac93e305620ab41e9933900b243ac8d1851325ba041c36188ed22ba0ca4022931702b607c489d83eb07f213bc5f98bf110662f5a2b7d1a725fa2224908913d00b243ac0838051001601dc996849f0a3a089493c86c3222a07d404191d106060cc4435886d023e4d049ec891b0286155c2b7857909d611b498b51a780b208bc87550fb80b208cc87545138dd60164875903d20760a949f18207002a002c2898781267e08d411692fd24f20d741ac90fb07a609848d2c7150491144e15286eb2a160a9437593e30016081c02c90eb207a40eca1d933f046a08b497e927906ba0d6428940eba8a611e4075868b296d459635086910f690cd602483351ec5458e19881f4a2c3013423545c18b8216ec31549398b2624e28aec04d11d93d760258f5ca2b313ec8abc90b11b145060d0947882d305a42d393aaa27b01648758029005e00b493c91d1222b1b0c888c32f03e9443e03a93ce8d771aeca1b510d85ea0de2885c1bb00da516a884c6c30e0d441e371910189861c1a87fc6e50e0d43ee136832903dd43be25f84688a2707d40f9832904c20f4a140c14128a509e633b81d682835114041408b865209e202cc513011e022c02c92dd099e4cfc10d828081174ce402c92dd0a26050402084cb011601a4955820f043649e499f8f678d863d8636f87068283016496e913b022205049089317006a13bc047851300b24b7424884c5099e4cb499f80610ef2086c0c98f672555050689d8f6125fa144c02c92dd00ce4fdc98b808f09221314267932d26724cfc08884ef24c21de4477891b0436155c955851d06c605048d14f6f807e07ca7b0c05925ba3d8410b92aa9ec3016496e8f6104624cfa7b3c0690a3a03bc8d14f638d9a07d27b0c05925ba40f481d8f61044649e27b0c03f00d223b27adc6c303e52fde28e92668d1309342778c528a27144c02c92dd0d1249e401f80e28d13089c1078223267e4aac44492fc84f309e40f7451397ee4cb403586890a253c062968b7497ef3c0499e846f0bae48442d591a300b24b7499c851d02162fda780c68922762fb601d893c93db16ac24d847c8d131a24047495b807e021a344c6892346019402c92dd12b64cb426389ed267d256e99e92110d12468c4ad846f0b56175c5f68f01267d2fb605284cd262e4ce40ad84ef17d93c06032805925ba27b610d80ef2555256e02c92dd02224ce2476c6e50d8621d62cb93e303ea229c0f94689811e016496e810324224cf4344932d0bae531236bc6cf03e91a2605284c1262e4ce40ad84ef16e5161e15d8b6688ab0f04141405980b250149554281a556))) (q (ReplayFast.packedGroup 6 0x53dc2ea94c312b154269e784c307760f0c21c86170c3e1a0c0e8c18903160742768c8ff1da153967c78f871e9a13bc1268da09da3252476853e5845e3f629ded3df0d693b467628ed102414ec69d88748a1ff1b943814fc780261aaa768c2191f2d2e9636f875c93d7085c7594949824208cc4a449e78226043477849b785762e8a4a4c121043608c43f08eab1d6653dc76848e9844e3a9a0a0c70d2895048609083bb03120f0c0c58439039904860a088ff1f7a06340c5812102fa05ec1b183671efa23a431285dd0c3e1744222818d031e009c0ee82151ea104860a08121129217740c686170c4a063c7d589b71e4a16842ba89eb13ce009a4dbc18d0312185c312815329ca05424a4c1211dc60f340c683bb0312063c22193df004e09f44e089b7015a25ca090c14111fe3ef477181211efa23a610a82211ea200fc757412182423ebc37885dd0c3e1894a7b85d5275504860148f3f0bba3ef40c4861f0c4a11bc36a84a10b56048403085d311f224049c8887111d23abc4a48c230106135c22d80af199123a6020803d1f5623a4792414191fe3ef4771818b174a43fc7d786d502823abc020803f1f563d4424b822b042a3e9c7be8fb310ae4984a848fc711d63cfca1a80610b5e11f20a0c235094a08847d38f7d29ee3f1c02b802903163baca848f3f028224da87fcba5005223fc7de8ee3277a43fc75753bd974a3edc47f8fbd007e13147a88215277a3df287fc18d031e08b411a8f511f4e4f7c02a8fab09623ecc930810f2a313bae0878fb280ab015c02a80531f5e3df49c78f3e974b23fc7de818d031e2e9401381dd03be341e7a882151ef92e967d988ff1f7a3b8c3148617088611147d58511095213bc5778a21810a13524c1c18d031e54a247fc81703e123d6264870683e30f341dd8283130607c47e08ee311ea3eac02680411ea23abc47f822d04263ef47be86c1099243fa47fc0411d5e3edc0268f5104a6187c312822d0452084c7de8fa71efa53dc4448fc70baa54cc79f48f583e23b8c7e089830c52185c312844b0d6e13cc28b8a2104a63d440248f2511ea3edc2d08575198d23d601f8eaf005223d424884b1093223fc7de48f5a86e23d44388189183a02b4041805700aa014c7d78f7d27ca3cfa510c6170c52112c28b81f11dc63f041dd83cd05063baa47fd3cf1f5d1a865d18d07015e36820f8c1f107760f3414189830d423fcc47f8ec9007e288430b86290a2e3be49c08f1502062e94277901891ff07c41dd83cd0506260c009801111fe3e7e119902c91ff08947ba86c3043208bc7cd8fdd0dca4f8ca8695488d4301340208f75044a3b2205cc093020602e20f8c3bb079a0a0c4c181f10d42094431486171f3e145475e84f111fd3e7e35086290c2e010428b8f9f0082094453288ff1fd13e7e30b86290082145c1288eea91ff04445d246a18c52185c74d8041007e145c5108a6518a507c60f882331dea1b7c77a89830022004c1dd83cd05060864112822f1dbe3b6ca9893e30d861a8235ac2251ee107c60f886b509e208cc80a41f1844a07c235ac10d04a20eec1e682830c52185c28a8ba483e31ad403d952f04a2260c1dd83cd050618a40c686170c4a063c9ef80490d86145c11788ff03e2169410c8f871e423e7c27985791b4923fe10c8f828d6b08bc36f810d04a2260c008801307760f3414193e311fe1b0c35a86a18d425522a99c5ad18b123fe1dd83cd050618a430b8515000a13c45d246b581de1b7c009818d031e4f7c361944b2a1a3c247e584f311fe1ad2a86c3c90c4a53dca8655318792189476d8ef51dce1b0c37294f70d5654360f88794aa130d8ca484eeb89e6314a510ca212a123be2510c24d04a23dd24c1c3bb079a0a0c314861713063f047718a210a2a3d441298eeb09e23eca555c2131d5d28867718fc107760f341418629031a062430b818f03ba4f7c01385171f5613cc5388a21015a2662520c18d031e54c24c1d50d07760f341418983031a063c520824f04a23b6c0ee802704a2063c0c6824f1db64f7c30b86290a2e3b7c1e683c327020ad476a8aab05161c8454a4aab9dbe0f341dd83c30c2e0ad476a828b27262aaaa98c1f303ba1a540134a4187760f3414189832a1a54c430b86290a2e4e045204eeb831a063c5378a71004d299653284f109da3baa532cef109e63fa2520c3cd031a0f0c0c7818b056a2994520802714e628fca998a6e9483062c53b8a71148254ce0738f0b09e63b52a98c3bb079a0a0c314818d0312185c0c78443004e29cc507851514de260429880af1de154bea97820f044a3aaaa97cf4d04323a9aa92d525044e086c7a655259ee2083c7cb550d87760f341418983031a063c7cd950d004e0774a92550d87760f3414189831f365434a92c20f1ee9543634a81f2930718a40c68617031e077c01384430d2a145c4c18ef92a1a07cc7ba550d83120934a9249838c2e18a422185172a1a185c31484430a2e093c53889831dd613b477849838312093c50880af049e260aa86c69503125434128952594e22844a8fc0af130554360f98eda94cb06340c78a6514c6009aa84c24f1db524d632683f51269541e378807710e907c619881f0aa0b02cc0ce54ff8e521cd435554cb8a5a18c4059819d248e532a470c8d111c153f640694e38e2618aaa70c1e103be0ad2a6ec16f02ea) (q (ReplayFast.packedGroup 6 0x3a7c07580a9050601dc74d9008853b08a47ba40eb9d3e00ac0828093014a0a7415280510db62e8c03990091e9610f428e808310d621a4a1a887701d5222644486e50c3e189403b94f727924eac26185d4853b18a430b8515093e12dc2559009205a3fcc36090ef001607c43c0829c9d47458c0fa832f0b453a7e7cd8da10432084c7e091b31ee93a6e28e8a929bff08547ba4dc98cd206da6d0cf9b044240b26aecf5b0285352e9fd9436980f01949c04bf797ee2f7441c8c0697ef20dc4288be2974f3ef42528fae974701dca004af191be10aa576c42b153722dc4714a9397162e9c0598be894db29b45498101020a3af2549ce9b02123bc2536ce9f1daa043c787436b86d63e2c10d900294cf3c4410d8f0286d7299c80a851d06d5299e10d89eb1f1d0dae1b58c6c93d712745fb4959831a0624a694949831223fe0c581cc8287050c7be82331f2d050e10c82211f7900ce0c4818b039d0026054800b1d5e002474f806f00660eec1e68959102e00ca091c6bd0dbe048a019c0a900123a7c7578ec500de086c75540099d5e02a447f8eb900ee3aac004821b1d89002675780a911fe3ae403b8075078603541e682b51d560a2c01981d91d4a3a6c049804f00160eec53386bd129209f400481f4806727ac75540098606185c3129107222a0cc47608ea30b463b342bb811f00662a6c004814294cf3abc05488ff1d7201dc1e6800b0776256614189499eb654ba47fc121287a3af2090c12111fe252408181071d35252647f81210152252474d8ed500de086476f494991fe0484088810d1d7923fe09080a900ca23fc76a81111e1d23fe081810b1de104860548ee302423c1c0828fb28d131a246a580df1add1a2606d8c7082733df479f83c30792062c7d38375068e357406d8dc8824301947758eae81571a5434b8026815307c409c80a9102e4052054c0a9015604e4090868904623f4ca7b940d20421f7480e468982721a240904139815202ac0ef8a4112b2299c09c8169893a12a47f2413994ce256405586eb27c60a240908949022202a40ef8a4103f205a47f281390daa0174049851d2aa105a60c7818d0156077c0b480270242252408886290c2e02a4520851111fd05a6533812112b21de40f880ab0152077c520881701de2524088803f02d213bc93088ef1236155c1138eff0a3a3d7a533c12112b21de40f880ab0152077c5208817129204440c68189031e062c2228027007e299c0b484ef24c223bc48d95430ab505a601f816894cf12a40b4495983e202ac31486170152077c5208511102e03bc090894902220f340c683bb031e3fbc2778959088a009c01f827d1ee2093462949599e22400c28e8be8929307c44a488171de9252609080ab01de3b5408580a903be06340c78949007e009c2228eef0a3a267a4a4c2271db51a26113800482d33fbc1138f5881574e041e68949024207c41e182b5015603840b4822706d73c441458f9682d33d341458efe81c31c34a7940ab82420dac1e183cd056a02ac1dd894904fa02a40c481690d3e298c509824d01663d7c54980e1286505a60b4812106d604441e183cd056a02ac1dd894904fa02a4520895909221a245cd824d1eb212a47b846898c52187c30b8625279e1a22520c18d031e110c020802692b304841b583cd01560eec4a4827d015218a430f86170c4a1444a928959098e1a263448f8a92b35494314861f0c2e18949e794e50d13083c146436b9292048476f820f1db502ae0b48121079a0f0c9c082b501563b7c76a810b0a3a2eca055c3c3079a4e0415a862906d60eec4a4827d02d202a409081f10c2e2564533851114821a240888f4d01563bfc36e851d01260a2caa84a6787860f3415a8959031a063c020802715da29b45338af095db187c0c486170316132c54ac683039d299e126851d1dfd25660c6818f092629040208983004e1a94a78895894833d647858f87049a14741458d8a93cf124c7f7498997ca2e1c0598ba292b30eec1e48491093a126c99e8f71204a16442c9824d20623cc419f831314cd0dae1dd83cd129209f40f886290c2e110c288812106d654924a4c169015204840f88629079a06341e18617031e07749ef803f0a22260c013894927020ad44ac8111131253d43b4877d13ce3e5c7818f87093a147402e8f1c93cf0a2c10d8f1093132a5454c84ef0a3a3c2a4accedf1daa14741458a98929311140908eef1fca044447fc4ef133105a6778812102d2040c9c08f0e855700fc5204169a7023e3c77880a902420f340c683bb0786063c15a8f0f051626244c28027007e09f4002824d173504e609c8f0a815304844a4816911fe02a209cc0ef1f0d02a6314818d0312185c0c78ef51d8a4054801802b13ce127c21e8057055625641268f7103ba4f7c28884d51fde348c5768aef0152009c0248f312a464e4442c813908a1256677a8ec5202a400c4f382ab00ae127c0158629031a062430b818f044a3dc40ee93df0a2213547f78d231b422bbc013804903d23cc46ff813d0106512422842ab831a063c27793bd1fdd05a64a48121031a063c4ac8ec5277a04844a48959202a3b144f3818f031a111476881df004e00a43788fef095608947b880491e6205a47a3956500a505a69c793e480a7014c08f808310d20aac0b4495983e21af4768861f0c4a4f6ca84938f220e) (ReplayFast.packedGroup 6 0x23d635e878321fd221e4438ea71d560844759436b80962562155c36b05563b121a3c6eb054a53d2146c28d068d221e4438229043a3d32443cf8304263d52245cfd9045a3d520d1c23503450dae1b58f9704263dc21b5c221045a3d321a3cfd904423e0a155ceab042a3a9a146c235043a3e5a13dc22b046a3a9a0d1cec504523dc209cc9e720290226364827b03e5017e02f8067031a062430f8617031605f404781cf0bea1a0a02fc36b00be00f45d981890c3e185c0c5808f039e133c341405f980e522c54a836b031a187c312818f00be022426684c70ba604e40ef8069004e0a341a380690c4a185c2d0836b1e363d147a1857503463cfc054822305563ce20d1c3bb0792068a146c0690c4a185c2d0836b07760f2479690011fca15d414681a3960a068c19b830d15690a36314861f0c2e18947d780a904460aac146434780d2189430b85a1068e50147db80a904460aac7b64347831e063403481df004e16ac5999405134606240c7834701520b6ca2e80c90e7a2d0a1a3cf250aea3eaa0d1cb05110e000a09cc61f0c4a174c1b583c307920dd46838a13042e0d1c1088139034616ac64c41a38c52187c30b86251f5e2c1414641399f6e2c147b6408986d62a5402f86bd0c3e0f0c1e48625091602241ba806500d6174c68381391f263e2c2d595150d7a0f341e1818b056a3df41118f4d03e609ec0908b93176a0b143be8bd08273341c30f86250ba60dac1e483c306ea0f3410b83471b420ad447a81a31e0e16ac09c8bce9b431af4a8a4d079e7a085c1088f3f160a3ce247acfb7042e3e4a0d1cf8b042e3eba02fc1a30916017c7c141a39fae3ca47a0861f0c2e189426684c70b423f2c2e988f51f9d017e7a0805f03b23f5c794861f0c4a0224032806b1e12174c7e785ab0dba341c4578fd31dce126c0d14d079fae3ca430b86250b423f2c2ba84951ca92a5668381890c3e185c0c58a949a0f002c01d80a90f06133c3844c0786d6301c01f8d071b423f647b882111f2d36866d0822b043e3d326d0cf55042a3e0a683c00b007650140544c0786d62ece6038fd917662c147b8821111ee3e5a5d9c36b1fb22ecc7de82171f2d301e1b58c071766341c7be821f1f4d341e118821b1f052ece0348bb2980f0dac5828c070456085447b8f82980f3d5410f88f71e992eceaa380a8855709ec15549e793ce400a582c03f14812a4e3c186bd0e950dae1b5803b0016252421b80a8815706340c780aa94cf06340c786a30d4a009a1b5c29d06d6021403488172a4a341c7de436b879a187c1e186c9281a07d452081f3065e09ec054806500d20ad41b5870d14ce1cf407e88771055299e30b862506fa23b426585a290ef1b9c3b0436b84f6205c43b80a900ca01ac1e183cd00d20ad402781210312062c533836b039d21de31486170a2202a4032806b02423ecc7838ee31f563ebc28e887686d719dc1b54a4184e24dfa509c6250c2e168430f815d0ba63e4c7c58f871e4223d62d5857519bd00be0179018911300f40a9486b8d9a458a14ec18b03125282140ca13015a298a075c3cd077606240c780cb019e011413f405b8932514a017c05b011e00ba02dc02f01d6016c7ba84cd205a0a74520806905010a7601780eb099a40b402d8f7503be0a0610a8f9a805f3b24444802e82d71b0447a402f952621ac78a8ec900a2042402d8f75005e402428e849f053a3f7414086dd0db23e6c0b5903a853b0a747644a939d92016c7ba82251f8129ce0c6818f03be01dc01340eb80b603ac77c83cd077621a430b86290a1e03ac77c8189031e29cc01d80ca94e706240c58ec9053a52847ee429d80b60a72444c05b1eea084c11682291f3640b44448fdc90d7016c7ba938100ca3b24037886a932b0aa407d486984fe07c631481890c2e063c06780c9008e143a02dc0eb1df218a40c68617031e0114434805b201207c47cd80eb1df20f341e189951e2a14745398fc1056a042c5d94a73808a06240c78a72932b03ac77c80450312063c4ca8fc114e709bc064499580ca3b240f882191f35016e0358ec903e23e6c0758ef900b609bc10c8fc083e303ac77c8045132a01bc034807700e63c5476490090a3a016c1378fc114e61b0c0fa86e503e22a4c1178fdc95271b0c7a590090c3e185c3129115066223d479a90370b4640a42e985ab0aee39ca0f8c0eb1df218a4022861703e129ce7cf8ec880b7011431481890c2e063c068805b0a1d26560758ef9031e011430b8629031a21a69ef81f18a1e5172075c0a501d63c5443481f11f3521a64348ec903f226546d082190d8655cc7e0499590d23b247ba8995045a40b20f8c18f031601bc0f882a301e926560758f15014a26547cd888700de02a24cacf7510d2084c764486b84263e6a434c0eb180e3c52075c6290c2e029428a818d031e04140758ec910d23e6c435851d20121114374806b14e64f247f984c709de40b45498995004d2a4e01f8dfe94e701ac0208a4109821a5c234486b81d63b2408286290c2e029428a83cd0776062430f862510d601ac03390091e9621dc7f98a93050a0df426585d32a1e40a2435c0eb1d9204143148617014a14544358ff310ef13bc5f4486b814a0f340c683bb0312063c52093df14462c1414280b314e521a60758ec9014a01a4a0281f081d704143148617014a14541e683bb0312))))) (q (q (q (ReplayFast.packedGroup 6 0x54961e3833eaa4722dc44f5519866209faa8ac3f529111c9605281968e4753bc73546878e4a1a1c391550f8dce1f6277cc3f11df20cdaa86c75b0eb23fbaa85c71704b539f645d8e7caa131cf40b255058a7a53c2a79c5311cf553c67a694e581ba4d9208dc54302352a6e6038a9b293d534e39d939aa99703745d954bfa9de279aa5cd361281d3a564278e94a94f14f408b54a189da15eaa44c7391ec951ee39e827ea8db0f6c4f34e7d9be236e473e823b1e41519e0fd8df0a8cb11c42f392c489f3100c7a6444d8a86113427c54579102238c215544983ca0cf27f9c1e31fe550f6307933ea837203412183d29cd719a47354fd7818e3f5a9b2d365113d50266c78f0b1a214d269a48d98a80b12949785257919e22ec0fd838924ad500611c827ea7cb10340db500381e6400a0a4c14929714f6e39a8f06a78345bca13927aa77b46c40e1539f81be101c877c23b057a43ba9c7c0db081a3cb29bdd49f26b722dc44953499e16345292bc35107620a428f3d461001651928b1d2b3042a49ea2b7d2b510224ada0d4c1a9018e15ba8adc07327c5441e3d7833aa1ff03e428f50ef9fb23c2a842c1450292009a81dc7170a1d40de4858f30a0630e2c64d4f598c963d62816c3f328d940a62228a209e6b18f43908f34a0431c3413f501d8d1e542a37ac3c707720f3437a501999d2058c6205009878e0ee419c500381e2009a800cdaf01ba350a7fec2f90f2929fe19c833b009207ca53dca7b14fe1aaa7f9c2f7004d3fbe1f8935726ea0be43554fe983f6459a7f2c2e70f093f764a6840d27dd3f669dd888c9faf194c0d64fd3911e3c2a79cc7c91e713f3e27284e7049107c630b862903e214527e5c04709b51bd69ba86f507a53f0616382d31b1d3ef60228f5a9f6f0114a3c4fab88023eaa7d7c06f0b2d3eae1ff8dca9f4f0be41e94e6b81b606da368c1630361117622e87ad0da134d669a89e71cd53e7e349868f0fa93d161f88f449f373e4c6f180dd1a993e5e0f581649f27036c06f8d709f1f4d342154f8b808e11b27c3c01d03013e0e3c786aa9efb22ec1494f7589b6134403593aa9ee301a49ea4f6d847e0fc4015935b04f93d7e06381d69eb3115c2874f55813a09227a6c0dd0cce06da7a5c877236d3d1e0f481649e8b09fc7a1c31d07a53d060a681ac9e7f0fc432980c7035a0cbc0b24f3d8eb61aaa79cc7c30d553cd60588f318a624dea46dc72111b53cb633181b69e530fdc06382829e4b10741e947e7808a1f9a790c0df052d3c760b18f1b8cc606d278ac6210a1d3c461f8814d018e06b2785c641296d3c1e22c86d09df30f1c1424ef582ca0a1411f82ec91b702c412d48b991b622e2777c29711762372775c3f105c207ac773c23f04fd3b8e3a887550d553b7e20691e69b43124c78e4bd18c9e36824f5c10b13d527b61f194ca900b1274a0441698d962f4209cc1690271016e02b805a80c301844f647878bda4d2211ec8050f0d076e0ed823c9db70f8c7394b4387ce2d0a35dc0390d750ac601b82b09da30f949cf408b808a022a764c445291124de030893682530c9c09441958d960652539c44514e53ae61f7947a9d4f1954a53448d80ee1232752c04d22b53a7e20c908510553a6e9e082549ce718fca824e558c7e558ca824dff86fa22bc13e4da181121b240fa8d07829606b264cc66d083e20aa603c3d905a610aa5e8c4650ca652fa5e7c63b296d279e31f89e6976b506c0da4119836e479408c4bb385ae25425d3c4df0c6e18325c9c3f124ae0ce25a1c64103392cce20c8ca2956b16a48a64aab8a92045a54ac06f28cd2a4e3a28f64942719dc0ea49e7815e06724d1c66710560ff493381b68a3f109428f48e987620ffc1a2842a90f70ffc15d823b08560ecc1a2c3450521141e28085070c550d5e362814086ab0d5c1d5835490f306fc21180fa825304a48ae419580960652439c87310f208cc110916690f345d410c916c90e7414c82a821b20c121c6829820f20a121b68a991670426415235ac2c3081e0a5a049c18d031e024a359c5c50fa51a2e38686e90eb901569c880548917002c9e4416982d23ff424b8fe887871cf406540ed8036515a05ccb6b027a2d8a049c1dd008a009a041c61f078620aa02ac6b3286d00ae017848b102e020c0a18093011202a403b88170106024c04480a9028601bc02a82331e2200ac801851d2029015640b80830286024c04480a900de3ebc78380550a3a3eca049c0931f7a08b47a8409384661ad2041c81700be00247578ec5011223a2015c70d102e0f2431281430dd625644788055046608948018f111e8e3dc421e8057020e1b2404480a91dea006c005802b0126512c0fa81f3065e0cc41258f310f2a047cab0828901da21e443d887310b223ec43680b90d16016c04184eb1fde12441be4055902e25645d38faf1f7a015411686d51ea2514c044890102423b8c438802b010525664ac823504663e9a4acd3e51f790226022808891eb54bc7be8aab1ea1122e1af802e868f0134520427b8efe0d1a0d1c27b0346122a13dceb304f63b121afc05f0c52185c14e88f50d9229041388045009a14441af895905190d7e3c1835f15250a361468ec51d56087c759495991ea290400586da91eb0a7402f888712b23acc13d88f51d89256602f829d110e256447a848a92b3017c14e88870346) (ReplayFast.packedGroup 6 0xd12ae1c407081e387aae0c8b3111a0f8c0568d3504b61c5c7b253bb881a4eeaadfc53112a134d61f18bcf1a6916d63df855f0bc2058c2da55bd9a7a20bc69c55bb9b7620bc6db4345868a39aaadcd35b04a90d1644d889f10ba22fc1a255b784564a0aac8c8972b2156d620c8438ab6302b4ab15055a0aa45bc11491528e471c8c7854d7f881a103c6bf4d3b9b7202b469d5409a12241ec115909a9be337c46888d8f281202b4ad7c893116e0962ad5c10f20ad3f1e44980ad1d2b08ec45b82548d4f0b0c1678d8e84cb1a9cad586550312099440383f12b621cbc74a81d5084a4dd4a974e959f8e56bc41c8e94ab6719d49b04fc784ca56bc71f86a715ae56ac32a818907e20754ad8872f1f8d56c6353939b2b5556be35394d32b5556b629880df022d56ae13281d6ab531efcad3c55f176b198c5da5535aa8e00eca9a52abab4e48c495590aaab4f569c110822d24255696071954700d20dfa88dc213223556862048118aa7f019403482b49f8f3f1ca97c807236e19d437394b8aa5310740ea55198202428292ac2d9058637527e3c8351c851d4639d92550871099635382651f8e0b7c11f8415072e201c1f889351526564ca8c959f00661c5c39d935726ea53a47b682f90642073c40e860f0ea21054a9f8e9f2a520ad23a8c1cf05be10541cb943b0ea208fc15a80f32a8e1a2c26a952f19e20b6c73190a69f8f099421b95a52b420994353880707e200cc9ba94e9039e56ac8db86e729ea564c1f8881b2a3256a43d182431f8d56aead280fca9d3201c1f886551d4e4e6c199832129d206b2ad4c3f115264e6c40d833128c1563e19981ac863b0fc418e958eab4f41f410a908eab4b09941cb86a707e21ceca4495932736206ca8c87a306620784120824302ca518401d801300161aac9ea86df01f221ccad1d56f18e556862168264ab3f11b4476804704f954661f89519103509961f882652b3b1054aa4c2df087154ee34e86a30eb94d061f881e92a75099635395492b2624d41f884190872201c132818b038a46dc9ba934105ea506cace8f39002600940a9534188320fc421c82e518e6564ca1d8c9b268233c2aa4d54905ca5662acec3f107a6098419b559baa9600f400b8152ab3333d441a8cf0ab2f0e3464d426585ca1a9c40383f1152610bc0e781890caa3a9c9cd872f04ee099419381acaa930fc4aa4841708711d7e375875eab1719cc0ba81c2aa930fc421c84130d4e073c9cd873b2a92562c70f5549aa92216c0fd838d2b2b4bf493d55499be6372c97e9548ab270fc43d487411035562e41a8e1aaab700549ea554990b60e3493d81fb106a37baa14c0af0331216e16182db1bdd1a9e353885b082a11ea9e0c3e713cd45ce117823304324a3a7f7c3e726a9216e42d95489f2703ec051485b8d4e10b4353841310b607e47f78207284e3dc43728413082e31cc7cd82c32781216e353841319363fbc353841722e650a463982c31f26459a0edc1db10b550a60fd8c72a2e71a9c20b80fa9fdf10bc353d531195a50a467986a72ab63fbc0c486eb072e077c2cb801b22e6554a7f7c1cf038a50a416f86a72ab60e5c3a8c6eb031608fc4788faf0b2e070c00d958b0ea2187470bc70d1e892d4e3dd8e1692b325647628eaf04623aca3a8cfef28951a9ea1482df047e0ad45a981cf0312555c77587550ea21a9c07680f7003e00848b9558d892e433aac5c00b002a0fc40f5827f04fa1d0c0654b53a852062c679882d2aa61d5c5a946a78d4e1aa48b9558985ea0dd2aadd42905be56225a9cb53169e45caa14d5312b1650a4656839725f950a6a988cad2b16556c679839728525634abfcc731936310416181fb01b655faac6c39707e20714ac6818b18e6309464d82c3080e07ec7bf83d30472335c14980df117a459c44780651686564c087927eab1b0e041f882f1078e0c8418e827d014a565464d5429ab160e5caad8cf307e256340e781892b2e31cc64d8c41058607ec06d8f7f22ce50a41e9559787e2078c1e382f7063a09f405d80c113ea009aac6c397038a563464d83f1031631cc16181fb1efe0f4c416824119ea43fc0dd8cd701be459aac6d58d07020fc41908c9b078e09f405282f12b2b31cc61282c3080e07ec5a19287111a1f6c4678350ab270b0c0fd908eab23259c40a558d83160fc4198831d2b1a0b0c639558d98e6326cac681fb07a64a1c13488112509563e13483d2ab1b0b0c7bf81fb19350f0e1e1827cab1754c4656955b2b130fc421c50f1a0aa43c40879170ab0f561475a82311d8d55e61f89578ab0b3ac47d482351f7d560e82a9045020a429a9e0d055278208d48ba5581a11e459c0809116aaff03ec8b3557d911e2d0a788c64f1e2155ee828905704564182abcc1eb0d7e0ce2abbc3d30c4e028aabac6ef00de4f8aab8c0ef0a3d55be06f8cd6aadb0194042800d01e955aea4880e2aacb15b4315556396864d1408a555d8faa1a4c381555baa920b94aabccf32aa721046785551a0ca20448315549aa6232b2a9fc75b11e23ebc28f553b807609f25c9c1eb17254f9e9f382b4a2e73bac3a887551dc63fbe4058feea247448c854810122e554d600a80caaa1b108ca86553388424d5a775c7371dd554c64228cf29e83193c7a0544580164f52229d44508a64f5403985d6aa5f020465e55298026517aa33d4671c39)) (q (ReplayFast.packedGroup 6 0x38c43d187a90f92568a193c293082a47941fa95df126a201c019937508160994af2865527363a9cacb87a928761d643a581492bce0c9c0d6850b1ca21d6c3d487a3298e03b481455e7a3ca0a4c20a83f5100e21bc21c55e587ea201c0199375039e51c40678a9d1cc6565c89555e38016054aaf0d197226e040486c54f3a84a44e2737c0ed28b538c60d08e309cc7398ca798e6e9ca317fc2f58e5125dd577e2059598a75f105430b886e9cf7008400980c89b9319a420881b49a6b10446e4440b85261d5c149841523ca0fd41718439072e522449a82651cf6071462d8c251a6a22344b48cf519361ef464d840b19ae19944124e7ba3ca0fd4403803326ea52241498265039e19549cd8ea70e661e8c1998321035a0f4c12280cd00263b8a72ec461029e4eba728ce5d1cf6153c7284e5d8a7a3972aeed139007e0cda35dc4910d7517ae67085eb19794d8e9b18c06a06340c465655d78316202443755c388fe1362ae0c245017a0a3aad0c3ff0855563e35e943aa78f350c6cc8db7278e36bc06e853d2b41560e1678c5aa3cb33cc8f282930eae554aac0c5f30ac255fe22b93aea9db0b3c6dc54e185b20b3c6ce4e5d8a6e39729eed2b5244e094c88e51a581ee538289cc337290207ca878c80d29d93e9e2b085f31efb192c22b859e9d2f037429e93651c5105b60b9816d004d390e11b8073056938fe1f493b29c5310247a64dbb90163e9a6d4c2cf05b636da68ed479019200541228237846e0ad2550c64b27b92a7674b8d0f015e36a245ec8331a39027604e91a4889f22f46dd4295aa8e00ec00a80c885270a4c40383f51efa44e40c481d5052a1094178d3751be50a567be81d5052644e40c4826507ea201c14a82f105ea107422783d29537560c878810102124482227c65507ea4e6c753844f2b1d0bc654e8aa10476570c7be8293227219541fa8295070209949cd8ea70e2e0ccc0d680a51536390c71f948905e238a47214dd5907233d2550cf7d15412a767be81d5052644e41fa8a9d1baa37ce32a81892bba4e6a6eacf7d1baa20e46f9513983ae3df614983f5100e0a54132842d00663df432a939b1d4e0ccc190913903593df61498295126a0fd413286a7072e31cc7be8c5aa8e319447b2872d2a5d3df611d8c251936570420381fb1ef93a5e056947085270a4c67941498ca60fcc0a44dbb9d2e20e472046b5aa96551c0d6429385261ad40e288bd908a32b2409cdbb1066367235ac29503aa0e5c97e81d5086e55fa149c29504ca073c35a81d708660e5c21b8c5b18e6326c97e82650d4e0a54ac08cf3080e08ec0fd92870526204c45e8c25111e52daac0c6a703162024212832107a603a438a8249001a005404e808503f65602ab1c5690c5538c6a408513066d0a5614a83f3031238c440495630caa4e6caeb842526ea5776386952ea92f525c79855db909236daab1d5312bb5520619b86cd067538c667a94811072558c7188e3f906a38fa718d56304ca0a541788dd51b3a08ec1f994891c5338a4aec8e30abb7558c656548199ea520467955d9881e037c332853109be230aa40d563106632b27e0c3e504b6520440a4f2585ea3c92178cfc105e23752aebd56303a9575619c83d303ca08e412b55d381b64fbc73555d184763f72ae2c3390d9229fa4b7c66512dd25c64b88824ab4706b40769472aadf3f3c1e95563852a31cc13281c518b60af41328c5b188208ec06d8fdd19ad4796ae58cf2a273113c1e94defa3ca045214ac295184937ae21c8de1882e073a178c2c7057a367214ac1d71bc20bc41fa8295126a206c40e87170ca244e26f0c2651b1e37846f782d7015a0bc41fa8295126a206c6f58717179e224c45b825903ca0ce41df95629bc30bc41fa8295126a206ca4487171bc244e6ae283e3015a0af411d8d351fb34d6c12d4de1852a0bc41fa881d0c5a206c38b9489126a09946c78de1015a34d4449890b1e62378a73ec6c926f90bc661281d718e60fa414a826505e236e469d82bd047644e47ec95a31b720af42038e7c9fb30f8c44688b3032e3f6412a513987c60ce419d81e5026a44e2178cc7307d20a541f395c5015a0af411d8f0b112622dc12a81e506720bd417854498476095289cd5b9032d0bc60c2880107ce5714056823b1e16223444988b704aa079419c82f1016a101c64d4fd9826a5122790c04728f134e633981c29a4f1854313850e954309946ce88391b750a5614a81d6945b103c790429584ca0fa414a88070f461ea47ec8419039e00cc8db867526ea1b9c5508a2d1a1e3a7ca638f650e9e033c69391391a712a867ec8295039e46dc37383e9083210e415b880700664dd433a87a90f461eac1328aa12ade316c11d95c11176335c06f8877052e1c5420391db193555be0e791b70dce201c1f4841900664dd43a789f5298d2a863d487a30f560fa41328aa11b1e37ac74f94c7015a18ec5e78de31eca1d3c4498de11bde242c38f8f309fb3309414a87ab04ca31ccab78c5b04760af46708cf5179e103c7ec55cf84260a42ae6c64b0a1d568e17a8e1caac70ba421c429587d21ad463995b5056e30941328c5b19e602b41f1823b1e16223444988bb116e0954ab7956304260a5235acc2518e65714ad18cf304763c2c44688bb0d6a33d2ae5c82d19e9572633981770385571e37687d0ab8b099462d43459006) (q (ReplayFast.packedGroup 6 0x4f0c6fb4e058f3238128d6d1ad27c2206a9d8d54b007a005c0ab53af87ae0c5a9d2c04904f90e3e6dc8789071d4e8e2b3862a90bb08ec1ee885ca73f1cf4794535f87c220529aac69b296914660068518a69352fc7a64f8f87063e3a8d2c01f00324692996c3f907a544669a295aca1ff139443b435387060d4a81bc6cb0f693f1e36487469be30f7c6f8819a9f4b53bc9c74f81803e006407a4f1d813e13a2739c4251012062c9ba8e7327253a6e00e801701f13a5ea7e88769d130fac20c880903164dd4a188e738e5e54ba720c79d1d110c2e203830a9c3b1e4c2b483009c371cec878881a9c1b0bf41bb47958ad61e5268ac78d1a292aae1658aaa9b2b0b2c6ca4a9387f22a4a704c28304861d9a701c4171bf70e7421c4df789be14c42934df1827a4eba6f0c7391031372e81b88929b8b007c00880c89b731e243e84db7916a542a6d7c717286136661f7881c9b2b1034ae94d8f827a1e7418b4d7f8dc61aaa48bc00b01f10c3620e95c8860f0c34183891704a90c161ee83049a87037cadf4d3b827a3382696d3a526b639ca68ec789298a1f4268ac64d0f690c2618482549a27010c9af48c787fe301a38cc2af01390c164468893016a22dc1d8830504a91a9e36293b0814f08ec9dd407d99e6309403e80a70e3222444648893116e0f843538c5b059e079c05688c707620952353c2650add01f6353807d08260facaa44d1184fa232e36488ca9a1f08fc9b88d0184fe29e6022890d8d8607d214dc29b0121238611692b2919700fc0fa48bd8d7e1692458c2cf2b611a9e353955690271b0c0b246a799e61a9c1728c2507ce0adc40947238452457a353ccf3184a1c8c35383e71027029c38c8c731f8e316a391c07d08264e8a2b7c393190d01f603e81d686a7204c486407d80fa09941f584350e4601f421a83eb04ca0d4c6898d151a1e0e1416781e7244e46b49f0856e86a7326c03e83b507720d4c1f5843511620f541c282f3117a1c6444888c918b6231e0f381db10220c5245ec07d07d6560a458c2651b2a0b3c0569591223a521468e9227001600ec11b90a1045a084c959927b0dca3eba409c8e108550d4e0eb807d04ca0fac21a83530e47382c70e83850e450d4e03e83eb0d4e10d413283531a26344468a8d0f080e0e1411d8fa51c190d4e03e83eb0d4e564421a83d5273e0d4c6e58d991f8e4d221a9c6a706a631ca0cdc3df0c7604f40cd47239c1653b46dc8d3b03ce4474a4292268e333c2c62d46d788123c721c7c68f0f610d1606e8e0280fb075c03e8415087201fc13281cf282e575c8db82a90f22147c096830083b702b4ad78f0a80fb01f40eb41d3809a1b5a03eccf304ca074c353807d1bee36646e593491a2a0f847e3407d83a601f40ed82e92b224bf4639877f03f64a44408929283b71a9c21c83fd0832105c1a28723256e20440ed835383f656520edcd8f03ce37c20e9cdeb05ca554a09bc1630cc60d4c99681b4814f0994643407d916237843cb826500fa37dc6cc8e1d269234541f081e7059e02b44498891224222dc464871d1d36386c1c7807f85c64eca03ec2651bc246b4458879700fa074ca70838f00fe382c6dc8e4105e6079c1ee83ff0856231c18a407f84ca0e3c3cb807f014e43fc45e83e105e635fc40940a7a44e079c4098d9d0eae576a03fc2651bf61d5c6e2407d8f2e105421c82b705c63714179838500fa36e469d8e9303ce0f7418a88cb116e09643b7800480fb1e5c20a843905c637141c282f3056e0a2413283e11c1243fc03e8d0f1a0234b40f384091e9a0c54464889c80fb0f841c282f31afe19040c283e110020bcc53e8a791a8636dc6d793c708123d3474b807d00fe226c053888f12be21749aa8815026e1c640ed4e099b8a0f841c282f32b7a56ec6bfc1e71afe3c2a6e2c2651c16344c7048d95015a1c7489048b19bc2564497e8c9b0d4e09946e2911910020f84639840703f63e04a1188b09b8b09947058dc51a253f1e0f38fc6a23336e469d946703ce4464a429214a84708ec62d539f84ca382c6898df71b8b4e7c6e24e0d87c220044584d7fa8462242391c2651c16344c6e28d591b2a38346bf8722ab230994a8c539f9b2a4e7c701551999360e14643434584ca0e146898dc51ab23654706818507c6036c11d83449bc337840eb50ff8842575c33a915d025a384e15481c29a7b2d0c052815a917b22f469e4dfb9c1a20cc6fd438fa1fe37dc1c78e12a1ff0e141c48dfa9bc356746f08439056e0b940e790ff04724bf46798c9b10020994639840703f6321c1f083851f0222c29d7d383062d43fe0c58265282e20241e9915d025a007400b90fea3cb003c00b8084a24319041f39591168543c6141827f205301147b14f3d803e00440654e8f8c36144270fc04500860cda5a9ce8f16a6387a747c7bd0f7e3a3a718d12b216a04048c0440ba23a54648b743278eb23cf2149c3d904b50996193818923ca0fd4403829304ca07542109375081637cc6ea440b84ca32b2193c1d704cb47941fa826508160c9c1cb8da91c6219540e28ea7066606b40528cf11936335c74b8c409ca3429c3ba90aa9c630a4c20a91e507ea201c193803326ea09942058da9086e073caef94711cc6033c54e9120864f0a4c20a91e507ea201c13280332bbe10e419382f50b36575c9d790f10542073c40e958906ee) (ReplayFast.packedGroup 6 0x40e54d81070206042c824503f8226044481f5123802a002c06450f78de21aaa82fc04708d1412e891904b20be043487b4f8b8a163e2aaddc22d04264a7aaafd557218a557c870504b8206041c82546138c42184c2d155b1877e0ed419c55af8256054aad1c20f044a425aab8c1dd2ae1566632a8820ab2f4aac1948fbf1d6256161108f7eaaf755ecac24e1f9c3e51e2acac6330c6a2e3a7a0c3f31e81051e2b28146ab2318d43188b88ab1f12c49844f2583163c92ac4c63512a1561e89e958384de056aabdd587045e08cc7ed4e63a2e6398aaabd55726221264991557183c209faaafc49721a1555e25284b126013896318862f1c49554e364874caa931c5c0155525a14e087493f551994fe1a6c3d7550b8d7e1b0c19c54ed8d8211aaa70d0472142044485a54b987ea531c4105409a45e4a0410990a8a2e745cca04821b04624242a04d1732136085c85c509982a644e2843d4092132083c8435409844a086490e4cfd815e33f2531c2f7130a0aec4c042f785a60b1c531414785ee051a9bec6c91edd04ce0bf81328b1b18cc31a86311a5116162c68584a6db0cf419d83f103e54b6e98c932f094a436292dca65005d475e1f8925aa3a71b1c2324f8b8d8e3e2a8ddc03d067d461e20f87c31c1944c61da833692b701ac4ad5107913206d280cc0b1015a33fa7a1c5e50bd2337a194c3291e85400640482f52abd3f067cf93989f373e6c8008fc1042a08b4a0450019f3608d410f94089f8341fc11092149f373e6c7e08211045250227e0d28f042642e27cdd241243e08748444f879f0e3e6c10a822d21313e6e843822124393e1e93590e104264a8a73ec6cb0f5d39be1e383b9067d398e731927b250608d48474e639cc642ac10f90a09cc7088410e92b29be31b0c35f946102ca09fc02195249b5f1b0ca0f4d8780da01bcac446f9857a374a2c3c5870df2361c1678bae8b0f29ec2c34da98d361a3c3d74d2d85822eea678c7211f810d4620383509743179462c4b9b86761e24a4091068b0f161c1668b9a956f0e2c5b64a7b858e0b4c624485b8cae16c23b5c0151f0d1be616182b917411abe059871f1a591a9e0c59187038515be753936d27350db68b093e1290a056a1a2c6171b5e00aa17ec64d103e2072168c79d1be10a6e179885c80fb44c4132829b073a0a6cacc841900fa0fb41b684392a3233c44ca82d11cc6474c17442d188320fb421c8189132a0b44338882b0dce20249ba87591c8246ea168d51902fe40648a38f9b068a0b7c80081e723ae4f8490b948503de00fc3b5429bab32106403e83ed0312202414d856f0d5e0bf4168823f06b70f4c1ac82b485a30db467886af06b6563c9f086a7068a0b4480046a799e21abc17e835b2b1e36a437c917486b701f49cd91ba85fb01f41f6959908321abc1b6829b19e215bc404818925b6563c353823f07a60bf41ad94870eb21d6c16d86f925b21f6c96b86c51cde508a353d59908320a6c96d958f00fa0fb43578cf10ade20240c4937527c21d643ad82b3055e0f4c17e835b0d4e3a9c362832714f60b4455b46a79b521c5c3538e7d0df21f6c96c46af886e0a6a2b7c29b00fa0db442d80fb1f3610dc67888410ade563c8ba87e10d5e45ea2b7d39b19e50a6eacc859b083201f41f6836d0312202421c856f26fa0a6c3ac875b054a0f4c1bd8e0d05f605f407692db0d8a3a9caab537dab3201f41f684190ade20240c493750f921d644138e412aad4b6e03e939b2aad15be03e83ed2b32106421c836d01f60ba4678856f1cc6474e54991ba9c8306247205019a032326a8e8c0fb22e1390632a94b89ab31af49be4345868a3562705c6cd0f6138167028e411c1538163cd8e04a37721046794e899f023a24355518783b60f4a898c36d03a944be00e82fb23a537ce179823b23a10bc6212818910120fec178436d80fa0714898807d038a5664404842503124dd46f9941283b70db40ed476ba25e46ec3b590bb0202461a8ddd0b902024612898c3fb282544be898876b225d0d4e1ff8352840b01941024f839ec607d4364881a80fb01f40eb4917801a245a03ec07d039d0276006800b01ed01f603e9599083202741f5843904ca062c8db8e0306b64b6ca0d887680fb075c21b807c841b4d847c1862a80fb0274acc820d04da09c40eb8265083201f4a18881b0c1e193436687d78fae20aa106c20d039d3a26076802101e91c8eabd82350e4534ee8aa9185045a55ea106d599236e08340eb959904ca027403e8e890c9a2a740aa856f237634ec64351bba376471410a91aaa8e345a48aa82152309083610695709cc73e6c7319180813b02740eb47f7a45e1fdc9184a9d87de50ec35f86bd1035027604e81ce83b704b4a5f409d83b60fbc0c59599101210649ba9471019e2a74132809d1c06566404e84371cc65464895409da36e062c20c94e108724b6c04e54e18cea46dc17482a92bae0db40e154bf8f220c0209bc409026d076e1328c8719e233cc61281db18b54b6e404835b06ce0f4c157851e9cfb4b6c96b92871cfa085491a409d90120d6c1b383d3013a147a924c665060f037c6fb430587be18ec924419f830a0c14183819e9faf0fdc7eb41db85b6079c38e81daa8cf0d0c0fe4d078c9e0fdc0608d06a84706b419a827ca82f085486d53c781b60462735c40f1cd534ee69d8c24a767)))) (q (q (ReplayFast.packedGroup 6 0x60e40686df10121d72076c4792c1e2034405880903ba060c36186df01da1aac0098f5b09e61d741e783bd100e20243c082830aae13b459745578f023f0c2ab80ef1f3a0864aa38eca8aaf201c4048f170a3a155a279c80d100e15620c1c479030613b427784f3205e022477b44f389e611e40c184ef101a202c40388091c9e1d7c04486c91dca24dc76b944b118214743fa475f89e611e40c184ed1f865894118821b1fbe3e7442b940d00b21f7481c44f388f2060c27684ef2c1e58bc8178efb0fce1b343f69038830711e4b07846f2886201c0c187e9174a40bc27982b11f7e03bc3b98f991ce2393410b84d51fb65034b0f44f38fd240bc40484f3055203f2279c75f1f321adca2188091e264de490d87e711f23bdc9c884f2974b060cb07846f28861dd472684d5007e24f40c1960f0eea368440493791cca1f9c28e8ba51dad36860c18e4f056320341e783c510121d7407e86eb0569060eb0794430ed20ac40c180892c5e3bdc6d08ed71c9f03bc7278f7f0466163c7564e4f8442086c2c78eb0926f3b9410d8ee083070ac43b4960f2886203440487851e3224dc6d081832c0e3b84110858f1d39060e7828ed70442060c7504da190121474b138e6911f6246c41b8552926f201c8178ef7008a09bc3f394690d9a3c4c819851d1022399a158c76908f2583c2379443101a201c4048da105621e1478c8ba5205e3c4c7cc86b709e60aa4475943528a2169c3b386e7206a24dc7a48fc71c16163c81984d51022393a7e3cf99078a0f2c7ed8377043a4dac7634fad8fb61f947058fda974b20244068f1908f2368493088eb286a2e9278cc2a51e1b1bac3b34ba5a886202c4048f8928a2169c5d2925f1fc52e967c482211c162e942c787ed1d9d2e963f68f188563583cb1786c9174a3e2415882212c190ac67c48f0d04360ac47634f899f321fb43fc8fa11c163e12158d4430436085c7ed940d222240cc3ed8f33056240d2786cfbf1efe3ac410f87ed1f5250347e24da180ba14740828da0974b202c403880902822cbe58f882d16311fa640688071f8d11e6b07880d100e1fa47f886c308f23fd42acc77d0e8d11e63f48ff1101a202423c8769174911e623c87170fd23fc43618feb2c1e20341e7880b077a077436f86ab002607cc2ac8eed050613c43c08b148ab31fa47f886c31016203436f80ef1f1203b43f38fad0432058475b4557965620b459744798fd23fc43618feb28860774786851d08f223ec48d85590aae3eb43f38eec88f30174405880928a611e436986d90b4e1f3c7fd455982161474406880b100e202448d85590dbe1aac3facb2b10622cba3f4cfeb2c1e510cb1596291e1a589c47d891b29ee3eb4b178ff50eda1fa47fd85571dda1f9c3668ff70fea3f34b1696231d6e08847c4455789e204142ab562f901a201c36482710e9958b6a0687ed1fed53de118823304363f3475b8f8900d253dc3f48ffaac573fac28e8f0d2c5303bc7c482210b1e3adab13c05d0a3a49a20c1c26f030513ce01a84f2ac4b3b2c1198fc2ac4316a47d1538da71a19f2158cff1056223aca1a86e72c41588e40588090dde0d943e85621901620243e787d10b4e0d94a288f98ac3f2044819475f901a2024152875ea223012488856159fbe08d476547db8fc21f6c819560f8c4e185428880890a1d510ea2186c309223d82a21d44329b2583c7639007093e405aa21d60f29b2510c75f84a51ffd584eb0b837cac1f1244b07895b2c2507be1e783bd03de07d43648282ac1f583c6bf84912c2a3fc41be96172c3b35fc0ee86cf2c3743dcb0cd60d1f31585e3138615068e57d428a5615ac1e124425b82212c2a52bc7c4561583ba1b3c87b8f908fd31fa43ee8fcd1c163fdab09d60f1d6e1ba4b0156119d5a086c758560fac1e12a4258849112b63afab07cd7f2c1e3b1c248895a9aff07743618d7eac1f12ac80b560d84323efa87bc80d1016111487b560b90162024b0555c790162024ae3560b8dda17143e74e0b9016201c1988e0a960720bc58156098b921f3a6bfc80d101611146bf5607808a09bca3444f389e650da7f1c7f90fc23f8ab02c5c72421580e406880b03ba110c36786aa9a9713b435b8d4b0ab5580644b93c0abff243c44b8eda86470c8c8ec55fd8cd2103c4a68971914225c2ae8c0e72ba15436404950cabf710644155029866240a2afcc3f126ae506c3b055f789ca1452afac26f22c1514636e9450abe7192c28b45738ae642f2af8c211212d14feaf88be70a7e2fbaaf8c54d0a8e3932af7cccd18ba02cc6135221a442422c85d821121394886af78229043a4882af7d24304264a42af6c22f045248caaf5c64b0b3d152e2a5855117c9578e00b95e2abd3244c33e55e78c8a52f434155e587de206aaefc64903594d4632185f126a156561f79488a85318d4a148b8d909a2e32ac8c6e3090d50a631a95952b221ce4316943110a22e127eec0e724cd34ee0738fdc8e471c8c69d45b58cc616d24f5c63f2851230602e89ea8da31024368479585fe1e52029c3cd00561c5c1dd8282805b00b4029487b918221ea0c9c493032539561f18e54abb70fcc8428ff3067d5026113820f253d421e843940897271afc5c955d7a18a12a487055d386723d7419b55cd87c60672ae4c231045e088c84455bfa14e084c93f55bd8b2657329f2c0db27c9) (q (ReplayFast.packedGroup 6 0x53521aec35d088a110c30a475f8962563230ac5d92182126c86145d9894e1254867435d895e0d722e8c4f32781168e00d8013010d15c62b888d68b1f037469a4557888a006c0098443010a134a279c0af249511e62988b2688531a041e8c8090cda4d821aec445088612d425192fe868f19b4ab3433180763f2a197c6e70efe53d20f7d2d50b5e47c209fc35d027d060e2698706828f191c6cc40ed809a00b45399506805b051c0769013005a580c0e981ef1faa0cc480f87f30fbe060a0f7c7eb0ffa060e81186e1202d051e01681ef01da00b4b0181470dbe405a0a3c0ed08520cbc0a38182865f00b42649612830703b480b4147805a03b47c896130996088475f40ed805a0cbca6b814707a203b401696030dd6163c0c183470b45060e7ce821f1fbd051e0c1832f005a1b3c30a8623281a051a0c1c02d0d9e060c01688ed2c2e1b3c197943f07a211e47dd821b1f2911e601686cf11da585c1e8847909e6155c888858f0b4511e630e802d0d9e0cbc2ec943f0c46580c37385d111da585c1e880ed22c2202c40387af08f113ce01686cf11da585c1e8880b100e15dc3d784f28b473ea410f8f7e8b1f086c1188f848aaf3c9c10d8f2289e73f1410d8fa088f31fcc81c8fc50e7a1de4742821b2c423e321e8c32f01da00b4b0186cf0c3a1854311809507a21334265902f200e409c04483471dee3efc0888479281a444481985a31e6615dc37390350ba216a45ff4479865e00b41e884cd01da40bc1a38fbf0d9e110c406880b1fb6085ca258f9887a3023c197c0ed005a580c19783471d960f447ef9615043a40bc3728f9c87a303b401683472c2e23b4b0996030aae132481786eb0fd10cbe406802d0886202c367944b005a580c1978937005a580c19783d10dbe13ca1e8c6df1d8d0cbe379802d03a60f44b0840ed88f203b4575858f1d8e3ac4197875e8b1f1c5c23c8aeb0b1e1fd2575c02d0dbe580a3eec4cd011d11e601696030dbe00b4b0b88ed2c26187430a84790ab317dc34144798ab21dbc23c4559805a074cafa961711da3d04b09916105ca15642fb81d68ab300b4b0186e7005a585c47685571fc63eb481a40ed8e2e00b4b0186cf22c220240ee807b01da15643ee96132bea585c17286fd11da13642ab90f715d613c40878bf310722f5a575cef71dc2087c77447dd805a580c3edc6df0f091566076807b0e2e00b4b0185590fba587436f84d90fb524de36f8fbe8fbb03b403d802d2c06584c36f86e909b11566076861d0c2a1a0c2ac47db805a1b3c31386150c460df489e96130a2a55ec81491112a5515663b684788aaf00b4367804d0c2a188c7514147a222168a076c02d2c06051c26486eb01da155cafa961711da16442ac82211f1115663b788071dee40cc27888111ce1155e01681472c061bac26481d32c320f4603d83cf07a20f14abd82332b2d03b6016814709921c5c07685f711da585c3c240ed805a051c076951d005a051c264871722c2074c47685572bea1e122abc3cf077a0a0c7a082e503ad11e6403880908f23a6441b8e9288f3210ca0a4147805a44f42c887172c26580ca2186df0dce1e140a387db1f91051e089877317cd03b638b802d2c06458402684430c4e187430a81dd01da145405f80c70aae44f4ade859126a2051c373847929b5051e016960303a612142e3814727bd155e01680ed0bea12f48b086270c2a1c5c28a80c7017e580c02684430c3a188c0ee86e70bb611e6a6e81ce865f00b40f7c6cf0307110c406880b289503b61be85f311d900b6076847900ee1b6c07684792a8a0d0c03b86f11afe156403d818328860f141e585571f7e044ca5793ab09b6171c2e285f31e920de40168f3300920cbca5d81ee8aaf0774076847921ee1b34aa28d7f0ab201ec1198fc52af60d943ee8fc888f315640768d7f08f2155cb0c447988f203b46bf85590306583c49b8ff11f3213b4575821d1fb6382c819880710222fc2575c0ed1afe15640c1960f0212043c78996071ded24de0768559044208d47c28e0b1f421fcc3ee8f952c163e8a3f4c2211f3911e60768d7f0ab2583c0ee8479205e1b24b17961a89e708647cc447981da1564b078479044258bc7ce80770db511e623c80ed1afe15640ee8fbf1f86088436490f71efd11e60768d7f088a1564b07880b03ba08cc10c902f1f321fa423c86f126a503b607684f3200e15644068809046608847d88f191f1913ce0768fe70306583c0ee86c309e515660c1960f01da07742ac86c31afe3f9c279c4f3201613b4406880b0dbe1aac4038809165d13ce361960f09e5156607685591d76401c01f808501da01a47c680ed043e3f4470587ed20191fd63c282b08ebf086c7564559812a1114406880b03ba3b1c37486ab0d9a3b3c3ee87f31da6582c7614095807e02522abc2332b0910a67da821b1f21060e0768fff1afe405c2148183203d10a60768fff1afe405c0ee86cd21ee10a223cc80d100e554a0c1c7dd0fe6408cb05901281db03b40c1901708f21fb480f4479901a202423c8fb51e3210a67c88221043e10a223cc233046210a675f940d1fa9060eb0786c309e603b480d86c3101a0f3c40583bd078a201c40481dd0dbe1aac0098f5b03061e047da828308f23f5421c842915ca20b4575447981da11e430a88070c4644548148f2f0b4a407c2bc88111675) (ReplayFast.packedGroup 6 0x568cadf4013804a27d400981cb13b6006c01289f500262a0c4198a088037004c01289f50aae280c33f8b2e802700944fa8139088e110c00986450c2a144439e8e7a802704e434a801b002611e4769869d00422c6401289f50aae2bac34083d1105a2c7a224c225041e089c84d40218e921a7423c802513ea155c09c86a30d2a004c22180210d0219fc06587470e9a496c9b084490166547a224c44308923bec2768eec8e931a7423c802513ea155c09c801300421a0433f80cb12f61d243a3c2e50e8d1d2651b86a30d2a110c3a68a1124b61c840588efb26c111e6009802108f22b3450c80cb132202bc01289f515a214c42244747803602a49b083bd079e1c76016827c8d3b00944fa85570cfe1a0409c801b00260084403931726c203441dd80a90efe4e4a2d1d215244e086483f4479804a27d40098021019620e423c84490d3a00944fa85a303991a7658f8a3d015e26d22d1cea30aad11e64bb884508f22c642988b2a88f300944fa85a3039911262ab8ef11de61a0433f9360888b0fa45ff40258272009441b8a0888530b3c0f39102827354ec09c8429139627d2214d53b13fa04e42148b1508f226aa214c999161215244cf4183a7a220aa09cc429030654ec2ab8013004204e4541844901921112224c64714660eec9c9413982722792214d53b02721d1c0c186a30d2a10a209cc449030654ec2ab86a30d2a1a7409c8eb9085329443a541398aae04e421485fe8e03196433e469d9cf62754222c8090cda1a0435186950e92111c22193610a2e00bc38e8b59150e1c7c58c4139938a54ec404855702720d145d241398892060ca9d85570d461a7434a844508861d2473d8a2113be27d432185f715de0f4438081389443111c22195f293ab277c4fa49c5aa7619d433681cf089354ec5418ebf13e9060e0c189c52a7620240c48a830aae112432793610ce210a42fe4449952254ec3518a830aae1a542fc867115ca54ec2ab8a8307ee1a8c34e876105be20240c485f90ce211224e2d53b03061d1e54189e4889311240d4937088531a7434a84450036004c2218a2083071a8c34e87612a76004c01089d501961d1c52d8183138a27d20c1c1832a7610a42ab418393aa1a8ca9d869d0ec2008400980cb0e8e060c00d9381010a29b252dd53b13aa0fe452d864714664e4c1af8aea94b754ec351869d0ec22754010801301961d1c4f24a338c8e0f423a3c23f08462024351869500260fac16f828304fa1c5c3a38a991eda07d24f2c9e513e9060e4c8884f030527560c18a932a7627f44ea89f493fb111c221864507a240ec01541838aae1774351869d1466060c4fa863510862d641fc8761164e196433e8941111e241c549823f135628cc009802101962c5405789e71e620f6c38b89fd15bd060ea9d8557164e006c01089ab0d02060c07b818307a2296c06e8f0e9d471a040c14ea1805a09fa510c70314412e9622384430892001c2c28ba48d5f0f8c3574af5805a0f3c1de82df04fd2b96597874695330fbc21c4a91888e110c32980c70a2129de9b281b691db0b7c4764a518d461a5422384431cf614440ad86510e9127f616f828293cb21444268ade93bf27544fe49c5938a2b7c4258b58938b211c4e249d5908e280a4e5c02513be14e42a8899e938b214c57249bf85ea44e22a5c40902c6569a29fc53f0a8a152a4a1c4a521850d7633e890b1285009642880248307062c750411990c6250c33e402593ca25dc0128183137e2944010801b01ee1a7434a801306ba0b9417181f327c60b8c17282b713aa03744e28119081a272a4e2c9c522d5275654c8a7701b6103411d8ea30232227c45f8291138b084c002435d94a2008400d80f70eae271454c82c301b6103408c807b06b9271600d802101ee1d5c00980dd010a272c1aec69d00361d5c9f1869500260b0c436916703ea07ec3ef89d48307284c012c9771dae276c34e8695088a006c0098443004207143ab91b701f24f8c28f80e3138a0facada802506ba060c26b8a9115ea037c43949c58042006c07c8e7b138a0b3c54d4ed78d2a006c00989db1da70b940f986db0f020214767c4371f35294632c865d14a1226644c867c93cb279429d89768fbf0e5c3ef4ec3929a137c073852d24cd3afe42689fc9d7710349e34ea3836e3d3406d8a989d432024ad94e9d8e724e6a74cc63b0f3a4d72749c3f90e76206a742c3f924d939c60cd92990afd393e15d95d09c9b1934705c73b2861368639d8ee69aff0fec0d64bff872e3cea581c3e916050096012801b06ce54025d2c64d0b4904de17983870f7e04da59dd235244608648464b2f900e062432a936096070bd41cb833a95ff0bd41cb841306e92bee6fb939d1119277e4d5853b164d155e2ab89de95df2bbc57d86a30d2a2bfc3a3871b005e0f4458145a38c8e201c22384490b452bae00d801328ba02a24ccc53d0a5e2662541c1890c920f42539c2df2709277e1ae89de94e3191c28d45a38316168a38ec71d162a1c84541471d8e361c745384937844e083c95141ef83de4b12476c41528811ff632387f58cd61a0a2d1c66f0c550d761ae84910b451fceaab84a3097212bc98147eb8ce218aa3f4c4950942431a3efc3e92b690d761ae844508861f7c86290d1092643623efc44508861f7c24f84ab26011f7e22284432612126498c46158c8a))) (q (ReplayFast.packedGroup 6 0x77451c8a89157602b40f383a122093c5e1fa842703be004400c81dd010a0e847ab440b873e102a47fc807084e23fc9ba94f9084a1c024e6c39113993c3e20d837e9def07840ee83ef04fa008a772c18b100e3cca588c5470aa22c4276ecea301b64d92767d095042a434a128c3eb05be1054ab88f39102e0942756c1df03ba3b3a4e8c38b13a13786a16868294df02b40578a6e9b8b3e9478549ff908a27fa4f2c51d13c92d3e2af8ba487ff0ffc9b18f0a969708547564ac3857610aa4dac18b13692a160b18ee49503223476d4a63907e28e2502c6511bc1276e15d8e54938f19ac2f88682938b214c41f8b5a938302b40cb49bb9e1e213c5aa49b5901210949ba47b1909e27e2380c8391409094e29d870081a3008c53180d105a61d5c77b417b885621447d540f58caa35fa068c0d11502260416a89a681a3263456d82d714d1008e068841713760344129802301a2104c00c841702f6105400f80f508321a7c35487d113a2077c4b980db0f620af44e047b1a2ce45ec1a7914484a710544e3424d8b06540a068c24d01a220241298433908620b45a7425381a209344038809049f2d7c41b8b4a849b093c12980d11012004400f8f2b03960324126871708661ec441689b08f6320243d8882d15751ec60ee87b1015a44844da8edc8f6320244168a388867201c4ff424f81a2201c127425381a20ef421c839701a21aa4404869f0fa210cc403825316be1ef4561443383be07747e48f7b041e3e8a129c0d11012077c0088019105a2a2404289b1059e267a128c1df03ba09447df8f53042a3dfa128c1df03ba276c4e28f72849f2024542882d1511034600881e10032078c00f824f07de3bec1e9802b01521c5c7b280d0849f093c0f0801903c610cc128424f93823cec78b83ed07d23714127425187a606246e280a8849f1a5c35481dd0f623ddc1288253049e1fc488242538e2e07743f893dc84a3077412982510fe2489a7bbcf7704a6094491a4f77a226093c8934f4983be077488b90450426440a79dc1e103c63cec1e94f179e9225ca59dcb3b1e2e4a1c10990ae9edb487410d926a9eaf168c850821324f53d2601593751e920b3c4e04f4987da004400f80c903be077479e84331e92440c88b821122393d260ef81dd0036043c850907d0422423a79ec0110032021279dc0110032007c0c480c901513ce60f081e307d655c4aa483d29e6f1d141fc95709e67105c1f793749e2f0894107909e87870fac00881e103ba007c17283c32ae13c4e7898f1716bd3cbe5708adb105e2b9a540c2d305ba2a02795c0110046072c0a84f2781ba529a791c1911e3f06bc0e64f198f2e0c5a78bc83d16a93c4e419884916b53c3e42489f8943b004400f931729120332507ca0f01622872786c011003e03245498f3c9e0b191cab38739267d36861708da09df7062440383fb26e93bde41c8a889de710548d24ef18a5e49ba54dca9b020640fc82e810d21e93bb677685510a722dd2776cb7d0a763362774c6771dd244ec6664ee98a72151466247f382820ad23f4cee7046d17663f9955f0bb21fa48604ee7802a002c06548a582c60e1c3df840911493b962f095a89dc711c42f393249dc3200431c88d495f72bec4f345298cbe14dc23885289cf739ec4464ed99e9a14eca724ed78d7e4e62769d4eb07393afe2b4816f0ba93a963e387c10d553a8e32e93e49d4302b47ec89469d3f19b4afd4e8f87ea207273dd34b129939c633686471c1b2c244154bff9fba25325d2c63b027a39c25acc6e10f221aaa597c66d01f92cae071851e934b01f44d24b278c1e3a3a58fc27507de0bba58cc49d0aa6511c9344013812e010c0094b15a2c24df40ad4b098dce4e4c38689f495df1c3437486aa95d7056c7528004869319ac1a44ae58cba441c33e4adf8faa40043e7470f8e1e026c27440138026477a568c0132bb52b3600994b89533004c7f942fd80260bf2548c013210905b6009816c864f004c1934a878026400a541c0132a191bd600986f494b7004c79c4141802605021abc01306ad29460099352947b004c7714a3780263a7a519c01329b9288600994c89433004ca7f4a118026531a504c01325b9255e00989569407004ca2c49fd8026512a40fc013103d13fe00984fe93eb004ca0746ab80261aaa013c013004d16663c1859893cb1274932962693bf164ca8948ab808645021bcc80d10123c32189c04108cd0c46455837927a90c3e016830f1eae3de41888f1e861f3cdc18783131e550936016824d1ea63b941298fc293b700b4113821b1e9d2756016822704663aa24e5c02d044208b47a749c5844e083c7cc49b586263b62126c02d049a26d47bb424d849e093477d49b584a23b724d5c20f044a3ab24cfc02d1efe3d4c1098eb09333202c1e2880907960ddc1ba86e12c11264634787ce8b3f15842f8859e92f7201c4bbc34507a50cde1e383b9066d25ae0f38258921342cc85c849d21691d3600986c90281024e009809301511d26007948e8e8f20dc4288e2c8d471e24706469d8026461c19346959242242230ac67329b5111e20984468aaf0e5c9f4447988322a62223c3972219110e2219233248608bc8454443888642ec11292b4888757b411190ac87a325ac09cc1390446089c107928e8273458c10895b6804b0f3c7504021893a12dc860401b800a) (q (ReplayFast.packedGroup 6 0x23a20b6c01102d90c9e00883268d4b0044543469f8022296a34bc01114a1162e0088a3c89ff004451b447b802228ca1e1c01114410dc60088a1884a30044508424f802228220f0c01112ad077e008893a83bb004440f40d1802213fa066c01113e9013600886aa804f0044013402386e2207200fc04d10d5006617881d4802303344be81e10032551c00f897d00460facab88717005625ec128858b0e7a0784352869f0d2e004435480d128be07147798e8881a3093c0ee81df058a25f400f802311da0facab88717005625ec128858b07860714068425192fa072c12842c590e20864112915084a3007c4be802307d655c438b802b12f6093c12883c310a60b0c16289a6849f007c4be80230d3e1a5c0ef81dd08f60f4412781cb07861c0a127c01f12fa008c1f595710e2e00ac4bd824e88f7007c4be81df1e7a267c216847a930b085c111907a92fb27fc4eb44338cd64eaa127c433049d0346068899b12fa039c4c241e1803e07840ee94b3004526960f39154931b49cc4c692a5042643924c6c22d042a42723a8c7832735102e1eb840a8e0302cc9bd8eda8503160c2fd401f803e1d44380401f803e0a0417189d68ea3007c3ab828183be004400c81dd0ea2263421b8435050225ea3a8c0cd0ea21a7c34b8011003226b200fc69f0d2e004400c801f134a26b604287031d59269600f898d819a26322c5c58b134926364dd8adb10822b824c0c3f703ad007e06689ff003e0b944eb458b8b162d7c41d8b548b17211c4188b5a85030214443401f803e1a9434f8766803f0b9c21a89810d4a1a7c34b80110d52007c2c5897b136a032474489ad050226324d6c2e7086a25ec35486970d4a1a7c4da8e890022007c2c580c9086e260415b81df03ba26b451f80db1e063bfc1088f08935b08ec4d68a0b1a76288a4d6c0ad131b034476a45598c8615624c0c0cd135a2604422898c930326144c0823b019a26b415b8435105a26c44da897d1a76266a4b9c3f12001162e0c483ed12f5118e2b085f10ba9033606689728157162c23180aa9d7f19444104a998e1a1e121b7c1e915310da61b7836907a53aa617d94389d331b3c8884e738cde0732720c2e126e136863268d589aff0fecacc4d598d7e1af440c4b93801e002c0c04b5982ca074c0ad4a5f936a297a526c4071499273629d89cc950b10245424b1b827a3a62588c18b2a651d7e254875e95cf0afcae8410381aa040a4e3c643138d078e0f18b5895af1df46ac43498be20d22564c6731d7d2aee1f5959c8aaf104c2ab459f8c86167a556c49d2c4d0f3e1e083ce8e1f14143874025877a0092553c1df21ed2a8e0168f4e952f00b47544a89805a3dca537c02d1ea5067e1f1819e91cb00ecad2487b91ca21ea474c8071c810d6e20d835a835306240d443a5874a23a2534c18d225d298e1fb942294bf062ca974a4d8582495a521c2712b0d0d4e1eb835294730624a74431d805a0c7246dc3e511b5046e058811a92df103c4b74875ac0621d2517c6bd17250ca601683288deb0fe473943cf879e1bd250ec6711d4a20aa507c67113f30fbc20c8e0c866b0fec1a68745018e3f5c19a8ef493e315942d049d1847e4e7a4e2c2bd1db925ee0f081e3101210641e94977900e4cb247fc42307a5214e5538aa3105e2ab23a8cf131e5d168e2d1820f044a424223dcf390045102e2018f8f0dad07461c182f3275d04061fc8da081a3034406f80dd1485034654b80db149903360688807019a0fe4080937503a225dc79c4101820203341fc80d103ba102c772842d085e1d4477b8f3700fa2c44052847b13f220ec1658edd14bd11ee20a8aad10762a8a205c101019a0fe406881e103ba11ec39d828527363c32080c0cd07f226d4068810108320752080c0cd07f226d4068840a819b0344008801f020203240d38efb10a603344da81d4819b004400f810101923bec42980cd034e0344a44847b88f601f2429c42f0045040647f810101a2214c3d889a490a727144bd89d113e2108477d8a6312f6108477d89c50eae214c51749f191fe040406889f10f631ec4a4449f18d4a1a7c3b049d181a223fc9da49c581a223fc4e281d6939b0af406f9588938b034447f8ad712f604041fd82f1291211ea4bdc0d103aa23fe0688ee51dee10bc205cefb039d040640386a50d2e040479e840b07de3b9421793750c2e50c43a582e31f0229b23d8c3fb03ad11ee4e28ae710762b6a205c7b11e7a040417782e708f61d5c47f897b08162b224bdc54703be0774824911b000911ee08082e701a211ec77d497783c2078c1f7842f12f51ec606889f0881720fc58d42f78cba3b7a0dfc3df13cd04060088019010a008c3d881010caa06fa080c0230f6204046bf81bf91fe3d22080c0230f6203440ef81dd05ee075c0ea8efb037e3d244368101211e41f4108840a8f630b641678a6885ef008c06881d700460344a948efa81a3006432380d11df60fec4bb87b1262e28740d681c705ee106c7c089cd2a962a6a4e6c42705cd0bde06883fb0f62191c98b81c7143a06b44bb842713a21c043ab82f71f020b9c205c0192a96102a3d8c7b112ef03440e589d681a303444eb8f0d100e07840f183ef1dee10bc4bb48ff94de283a068c8ff07ea27343d8931714720adc0684a3991fe0fd43d89317084e3c5c173875710721ec498b84271e1a) (ReplayFast.packedGroup 6 0x2bf45808e5f0cd210441f38ada902b25e450d45b392ea150456681c90b65174621d8441087e0614057895c8b67174427589310b66205451d8b0916c1205627585b30876110421f8803102a061405784f7120a243c46b88970cd22d0c52e49319d721c5c498880314b628dc40ac81508222bca498c43b087e28ec5ae863f262e13d4aff8a8a8ba3281c2e88eb90e2e26e4401818514b624c22e8c4eb0876110421f85b30ba228d45b08a5d030a02bc401866912b917464178b09147515065668619104603442cd81c9039617442a0898f1082297477084091589174630c85d11bca264c295899c8ba3034427585b30ba22d5c4d48b091461174606884eb0b661d5c2e889af14ba3b842068aa88ba310ec21f8987141a17444bf4987939e262c2048986939f2c2451289cf14292c2621d843f0ba12b364f0866b2acd03361f7872d01992916272804c939f1024756498f8912263c42089ae8b672b3451a863f162d13ce220843d161106d62d981b4891318644ee84f3148a19bc24485dd2ace2782244ce49091213cc41c8a07068e2782244c9e3091214dc4ba4489939e13cc4f08a45038e35cc2f886430c3210ec21e93170e7220642c8815b25fe448c24449cf948a071c279844113c219147248d7329121ce41fa89cf103135ce4228a00948b35cc2798441149639c441c884514c229741a39489140a17741fd83f50f2e1d3c5068a450ea607745d28a529ce335cc4278a589ae73bd47388d73144a2114594939b0e72213c5924e719ce225d26b9c1911ae5118e33584629deb13cc5838e71132d3b7e0c481cc8b6750642d949cf8f2e27a44e78ba513713b5644d8ed49d4b011c3b24e718a6e3b7a279ce711d4a13cc324851a9de7121c244868f001611a2772c753090d2bce7568a24930f267457989869d4b186441c8b011d4a29842018b2d0a563ab44ba4a5b8cd2296a76aced513793b8652e8ead16513b7e2018eac9d4b39c42138619038e3a945808b5f0c8e20cc57e4ed58b1e278a756c0dd129d25e62a189789ce320e47388a0689e725d427989b89ce339c44ba84f38c3213cc4ee4e719ce226e2461c0df11853a964dc84f312e93a2650490fa89e7150c2794e71831219b44048e71108a2804753939b0b2a161438780f49ce339c430c85fa9ce74e7448e4e71907213ac30c85f11c92281c4ee89750a8621142798a011372146632481890cd63a9c9cd87270ea60f0c128878b0e1e13a428c80f49c93213c4fd4e0d88ca474c36588189bcb150c4ee469589ea1a542bd4d73835e53e2579c0e7129d15062a0852f15e52a4621188708c33186454889bc96b7522452c4a918cde2a446a78b5b1401353e323868296bf39cc3414a9196b62a442ee85f716be20e430c84411402281c4f489bd084a21c41fa89cf176b1e745d24b5f8c3226f40e389b896b721145484b558c8218ec59c4b09941224a42d944fd921613f2577c641087611043cc857a952327640e486191379296e3328a4e946f061449848158392072c5064619902a186451b8a71140d263e4c780d11365270e1fd887089e710ec21f946d0c7e13ca4a7c43d087e199c9e281b68c332a444f0861912ea20545498669082210f421f89e3138603747a6889b113e223c4318bcf0a4626e429e83fb14b5186640a8647146e1a0c30d861915de253c4f44aef95222782570d59515a352241fd81cc929f2a4c49a957f129e5082548c975152219a469a889f10c6278c21e843f0a62148a548c0dd13c525768ab84f69263110421f863f015e456240aca011262211454889d9039625d44dc8ad107ce18e44008187088210fc77088d7113622344ae93e51fde52dc5a189c90aee270c05288150e2e29ca548c9e90c8628dc54884110cd227644008187088210fc0e589b912ea278c32093d71e992b6e0c38441087e18344518897036e04140ce4acd8c8218f450f49d3a44a2362498c9d3030e27bc5008acd13d224c4568c66713c52b3633585589523146c5034a87888210f40b185b3125a228c36b49d38882274c528c7bf0812058c5da49d393a6280452886411372072c42289d894a3061c3318801088210f421f88d5125229442d84a37830e17742fa85f713de27a43318a8513a628dc50089318c7224c251bc663030e110421e8a510b6224a451b86370c7627844dc83fb147a281c41a8a5ba91227ea528c7b90f7632645034a3f8f3218e42bd4a3d883e21c2498c43b088210fc400879924a224c251bc43f08823b845008647123e10ec2bd87970f3a3a3c4e74a338ce649c2511c3e9289d288651080df01b635ca510cde501ba353a50ec1a1274a055a227c44f10a2113c42188371c9124de49b8f6c8e0b0c343824a1984ce0ca2508c6a50385283e29d8cda9417210c5f0451385ea144c19f42fb847e0edc17d827f1c8201140134291880e07ec1618290941310fc22088d493ff1cb402649f987160e1c63e49f58e7a29ca4ebc23b057a576245cc2bd04763cd445c88da937710641f78651002126d62d685a923ed26c6024890c935b47dc90185a923f5269e63f8c1b027a32e2008c0111c19266e00889f892fb0044507497b80222872009c0110025255e0088aee9277004475248e980222c22438c0111ce11a76008869c90a70044568481f80222b32106c01104190bf600882fc8d57004454846a98022)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c27a452190022364431852089eb25d427a89b3132619640bd8635129d13d627a89750d221a3c30c817b132618d41f7892305fa1e5c128857b164215f632c894e8af7264c0bd86350876110421e843f0af624749ce857d12fe2aca27ac99d0c3225d40bd89930c6a10ec21f884d12ba2684af2871709ea24149ce898693431a444ce868f0c320fbc17e8993109a2cdc128857d157126764c98843109a2d5a4bac99d12ea264c4268b24933b25d44c989a10a8e26724d9c9cf165126864ba89cf097618624bac9930a7214b429d895d12ea210c4d749798dfe1e124bac6910d1e18640bd844107de565449182fd0f2e09445858ba51561257630c89931626210c5ab83ef0ca21cfc9c949238e66579230cc95d1326186441b8ae9159e210c571817b0ea61d3c491864d03ba24ac7428a050e2e29ac4f68aca9247264c30c895d159e210c5718ad31246264c32c817b0c6a15f44a78aaf0a5a0fd4a448aca92bb21444c9492b8c9a077440c48e782f6264c31a8441087a4e3442d448fa756123c038851e8afb264c0bd819b027a2244490857c89fb2a2c0598edb09fa224a2b1c64d103a20641db873f0e5a1a7c2b18326902b159c7fe44f785e60e1c16844898ac219d428f89d30ba905ee244817b13e50656339847b038505ee4dc84f702f625d440a89bd038a065240ac9e90c5e196c40181af030e282476a4195907e27620bdca0702f6205427b819511cd16564bd84230dd21d820cac92b108d05a61fd859502d2065407a492b8caa25f42448018817b02f4492c0c3004d248e2f48ad291cf17a459c44f782f6205441b84f691ab17945a244f79402281c2f284f713dd212e2f489e8902b05ec42586330cf625d40c3881513c5211e2f285e91661179eaca81d48afb10ec220862f0af916560258f5d267a35fa0bdc17b0a4b20dc4c941959f1635fa0bdc979108e12244e78195169a2cfc5a884890caa25f456c817b109e2d220bdc4890caa25f456c83fb08761104a4494d313ba1d5c46a8a7d1d4e166c59a8a9f07b21e5c55f82bb0af60e2c49288e702f506564d08979139e21444268525032a13dc2f38b570eae2ca44d7892b155113de327897d13ba18620cac64f16c22ba45ae939b1d4e0714aca8e0b0e2e298458e8a8b030e19744d986310876110421f8547016213dc8ac8595032a3fb2292c84d10a225e44e7843b088210fc4ae8b6115d22cf45ae939b1d4e18bcaca87170f2e2c742bd89231216149427a495d939e278459c862f165226bc32c895c93c3268442889790876110432a8ea712fa0bc43cb861915a6291c3ab862f0af62a3c48e934b129a2b3a4eed39b1d4e1c9c3a981dc93a7176c2f990ea9343211c4e78b47168a25e41fd884705e2295459189a1030e14ec40a8631161a52244268b40939f210c4c9c48913e5263e32c852d129d261e592843d087e25fe32c8520828b15a40b78145180925e62448a2b12f2214450b4979891228ac5128659108e28a421d8441087a10fc4bf8a3b0ce225e420c882b108621343e387c1146a28c41e183ef1376240c40d8a1f144e1e5c296857b1ce614824bfc489106e28aa4bcc489145618b4319899b1469257629d894e89ef18c421d843f09ee03d246ac48911aa2cd431b8b0e91ab18bc3188b0a8c33214430c4847937212244f988470c6227843198a01091227cc74e884d13f5211e24489f30cae110421e843f108e1ee442d892912ba280440088d5030e212e4de884b038a2762423c8471402257624489f30cae0fec24489f313c6253c24489f30a7214b44fd948913c1253e21e843f02321482423c48913e620c44238a0713f646dc3ab89bd1392278c498c9751257103406f853b129d240e326899a91af19d44dd4695909a2d7230cc84d15b9179e52e81c515c513de052835d09ed17462448a570a5a293a292c547136512ee5949595160d122624489d90a4a072c50381c9097626f22a0c441087a3a2225dc0d1140212ec2a089ee8b670b7c22245419002061c74f87b90c32110421e866313ba26e43208a091252179c2d845258912276446b85b30a4a27844168835140256544fd4525830a18fc2a08525030a18fc0e485d08a8318642a085e713b9174625d84890c322b1c56a85e70a83200c220843d087e19843dd892a8a4b200c25d861915f229542e889a0897725d425d89e10a8217c44f485250b6615042ee86950c6e240c49181cb12622bbc4ae4931926228d2481c5250b6610ec21f890b09ee02bc46bc1cb13711a5631b85b30a82177421d8441087e3ae40a387170f2e1a52292c61913ba12ec2a189e0897715042f8861909762bdc2928537164114962a085f1097616cc2928b3711ae2ce406888351679235e2a085f1097614944208b368a4b15042f884bb0b6656540e481cb14a6289c0c38b55102a2c8225dc5410bba186421e843f11ae25e457789dd123a248c416939d1206281c25d87571392278c06f85370a4925e646b895d1402248c48185b30a82177430c9595097710ec21e89dd13f6153c25d495d8c7616cc2a085dd087611042bd8797028e280246bc8d7137124c621d8441147d235e0e585b289771bdc25d4815888210f421f8ead01ba199c1d789d28ba3150c334863f0ba115062a085b3891227622a0cacd0cd618642a081cb0b661a0c3168647039220544ba85431492) (ReplayFast.packedGroup 6 0x2064a4483b510561d3c3a983af0f12077402681df0bf635640ad829509a91016202885f0399101646d899d13922de4202931712e910164ce866f09ea272442f8cab16f2236c98b89290c8e1a0c202855913a626e438b939307aa0fd462c88391a6e381c1688e86937320e469b8e7928da18fc6e54405999217ec4de89351372316472a840519dd274e41c8e6c89eb2de446d899d13924c5c42f8929019e1d5c4e981cd16f2236c4ce93170eae13d432391b70ea61d3c47483f51372276440c8789009a35647f249d98e9e1ccc3bf869f073644724e9c4f51c4e366c68d8dd31c5e18fc6a1485f91b626744e4931716f2274c0e389d910be0b4c41c8db490bf217c41c89e08403080478749e19cda39e46be8db5016214c4a7849d996f2236c4ce89c9262e1d5c27a81c70d1203ec1fd8a3d13a64e6c4ec89b907361dfc8b749d996f2236c4ce89c9262e1d5c27a81c727361c5c75387ab1992316466f8cd5187e31c405886370a62182a4e9c8db133a27241fd931716f2389c6cd80b11c5e071c6b1897501ba199c298869514ee0ff44388e3c9393272467542d187222f3c168888f07562bc24e8c4570bee134a4e7c5f714e127264278caa937b20e469b49b9872232124d9c0dd0cce4ecc2c7412d825a0ad24cec99d19d126bea918e6a9187196426f88c2935302bc4d0d11928d926764288caa90bb0d3408083f90e72390402287e11ec50c2645a83d7080208ec184885c932f030401349938a7a39d24c7c7410e5e01324c5ce3d0f7a38424bac2d9059e366a27ac4f512e9261e16d82cf1b6525fe16182db1bd925d66c682c71b3525761f38afa923b037448e494f87be0672496cee728b5216632e892c82f721640bd4931aafa226a496c6591add09b6130826d07a524a649480b1015e3432494cda7015a349246dc8db19d924765d993731e4d1a5629880dd0d29239e43e887f2776223c1d389e691b7211427948d9811e3e6a1c4c3890855218640593ec8647108c404823f1fae031c1fb818906460a143498dbb009207d2191c18907ee031c7eb83d306460a1242fc405080635f2346c69f236d06060c0846a82f705ec346485982f6217a3ffc17b10b113ce2798b7919561ffc43088db03961d5c0e48c2319de30fc66a858f1136223c5a18f0b014a27d462c48618ffe32ac2798b79199221840e58c2307ce1d5c67781c9187e10444734861999232ac2798b7919d61c6c0e58c23015e18f466a8f312c02243a3ffccab09e6236c3ff882d19dd1ffe6388b7911b2072461f80db081a072c6118e9f068e335407d87b91e9a226c44e888f10c23c2c3ff8c5891b32de463881cb1846332446c83e7081a239e9a48cd491b7210467548d9839230fa46ad35902f9228e17183eb0e7a08fc3c2827f0eaa442242dc0dd15f5212e31c879f26bd1ffe2ee83eb05ca1cf4ada87850702522c37987ff0f2e2044aa8919b022645da423c2e52b69209e15e823b11b51f86210818b07e208fc7758dbb0b151be69a38b428d2b4d9469a46198e7a031ca1e460b81b6045c43e887f2696241c30593e48c270b844e845d1818e54222bec0a51e8115ee163840104763bbc60345418cb23352292c53b0a8e3982290c4570bfa184a27ecdbb15bd13d616986f889e733a44218cec89770b0c7f4448f8caa382a220c6670881121e1b887848883039c4a693c31de110fe32d8ec2887b137c5ff4181801e15b2096c12d030110ee1d0837a830301cc0c043af8dda123a0dac6710ac21934403881927261e9c1da83bb29c625ea0bdc993106e148430c817b0c6a06d42929595163a10fca18864d11aa263c59641b59326213429084f50c32110421e8419036a19d446b91b712061ee4373843b075e121c4bd804d0f122c8c42d8929111e12ec58989a90cae151c27e44bb8a42203c30c817b1d2629d476d84ba890f1d3c59243af8a42186433a8903087605ec4c986350cb20ebc4a7443b9096264a1d7c5210c32235c4c9852d0a76265a0dac1b50c3210644c9884d0a420fbc27a817b0c6a29645ad87530e9e292c2bd897b149e1744423857c836b186420c8993109a13d40da897b0e9e1d6459288d9154906d64c9865d109a148430c817b0c6a06d45a095950ea61d3c586857b164614b4423894e836b264c32e884d0bca2a1c21d87b90fc206d45608abd0eae236454641b58a42186420c882b0c1e366430f89930bca19741f7880709ea05ec31a8185036a13cc0ae83af00460c9c2a043af878e1a520dac5210c3250c44c985e507de201c27a843d075e121c011878d036a057434ac37f055a15064e488d913c506d64c9865d088210f40da44878e1a01344ab86df200910ee4c9865d0bca2a1c30c84190a420fbc40384f502f618d40c28441087a13f42a0885b075e0ea4494892d111e228c0ce81b7020a262c21d88270d3e1f0c474890309fe1c5430b91db2bc910ee21d843d20563fe480786e9097a121a27ec9930bca239a21fc17b132618d421d843f0e2e1cec27e45258a4a1a544c948d5932620dc2f48b3c8a4323544ce874f1326210c4d989930a4214ec4d748d99262264a290c8d5132626cc32c817b0c6a14844a748d59326273c41b8b608a43264c4d9865909ea18640bd8635030a110421e843f083225ec29088d489eb18644c9868f0d22210c27a8a010af70fbc17e44f59326)) (q (ReplayFast.packedGroup 6 0x19c0359270956305e45544aaf8a76151c7004aa9861a073c4ba81a102e23aa2552c1c30eaa23c2513ca73144e09fa49bc937245e4a0410a92ce94c3036c53041b5954a036c0da4aa59aee037c6a94a9f803a003c74d8194942f34041414217942e549411782169533202c3988024951f001454790b504264a2a547c2292be12a360028a8b951608ac108929e95174bc410a928a950f0c941e94a83a5de084494e4a7d85be08fc1f5927914e529d60b0827c88db15842364a6b861a073a531c1bb039d298606e8de694bb06349e64a5b85863b7252cc6330c62333a52bca990ecd295606d80df1875294e32e88991d4527564ea8ec6949f31e44188c76842f085c84b4a4b85864aaa505d0a7212e086c86d474784fa188c888464faa7e551a311c2830d9209f22cac6231c3a0f4a0dac0dd1bd1034ea0d804c817719dc2ca80bb17ee166c069873b29a606d45158851170a2f245ed84f7177d034e4288a0a817702ec5498a488177165405d885114921cec7498e852b2624d49cd87a30c5a193c3a38547106e348471d8e350bd2196433e893f1282223c48380d294932144504c8431961046608c8df68c9f1d3c3a9804c8177165450485950cee113c3ab88511492292c32780bb01be293c1f083df1a3d293e32c88431c562bec68f40bb8cee02ec0ea464f908638ca05dc1890cee113c3388809149e15843278d070c5627e405d4a4f8cee113c2cd839b13e621443c687b313d24bca525c8431bb129264218dfc947f19641834a3b897212b48614a09a9a609e22cac59510a221345ef49a389be039c4d145958b2a2a4c387c8511495165633b859510a2291c525864d0dea07522cac67710a216540eb8a4b148e38944ce818905e24e6c51a884d147516564288a47149619dc0eb892907f2166c338880903120bc432a939b141218ac3a08595127613a438785db002a4ee40d64a3b947635945248a3e949721344218e449493197444c4a47906e21347234a3f9bae3a8c6b24a3b8bd238da514ca3b1452358251dc0dd01be352251bc4d10082136251ac741150528c63088f1494573a4c3a789eb8ea6094222ec1eb0dfe117240fcbf30a5a2ff22b8c6ed0dc213621d4c651103d034e31a81850cb2279c05784df13d60ea42b880d28a672e1c2998b8a9453036c6e7492987f218442b3881d12524e4a513c04528bd28960628b58943f52fc47f4545831a558a147c28f017e009a05cc0b916ed14e62a285390a5a2fba2a2cbf90a8a2fa250dc243050523fe404823f11fd285e85a928b04324ac24dcc0791372081c347846c942b2adc5b74a118f8220245088301283624ea508c68f0d261a44180942a941b43ac28f4a098e5e45946bf4a07858e0b7463a49f98e263c724f9c9f313f102ee28f80bb236d27e64fc8c8e93e727e44f94a0182f205c401349fb9bce03746a849f3872231ea4f7c0ef139127a671c8dfd0f3237e2395c4250e561cdc4bd49e39e022dca4f0c3f703120f4ca0d823f0ecd27665c88845172d274e2f48b7693930bd41bf47318e861cc4026428f851e009a4dec61301f5135e48681d309ad26e603c891509a915fe3cc857e933b154429d85471cc9250ea58875f12864bfa4cbc53b0a8e39a20edc421142102ee1fb818902de05d40de81bb08f6076c50180bb2aed0a3e501828e9327153429d85471c95261e00e8569247925fe006815701e90cd6309833492eb02ec4cb49298e821ed2437c5e919cd217e2a38cc490ab08fc170827c8f1b14ec2a38e228e971a5c57a468990862134604460b908621346c04525906e210c60644f5906e210c6c24333866611e413588db080a0fbc172841708723a4c39d8a93019a1d5c8db86e704121d3c9e8851f0d3e1b348f34479909a33aa199c677019a073a0acca770c02182a066c15911b6033420286551c160ccc5bc43a390c2162a199c2cf18b105660ac88db019a1014aca81cb16f214946744159880a03340e5815919d21d5c135415990be0564199426b906e33ba0acc40511b6033432a877f2861033620281cb16f213d406641299d46036c6f740cd91b6101432a94311d4e1b145bc81cb00fa033407a818907de201c094898712fe09ac20a8023064e25d2094c8db080a0fbc09483a3082a10e432a9431019a03d40448b79039601f4052885f02b200141cb89b9133a03748b8945b28220194adf43a38252217c199cb790d1247420acc99d13723b64204884d1c3104a646d80cd01ea101432a943104ee1c5c5bc81cb00fa0adc052885f09ea26744dc80dd1db2045c1d683a310fe22d412d884d1b65033606684050396264c5bc40cd880a05640d081cb11b619546cc94310d8a04a4066827b8f420c9a066c8db0caa10146cc8479066624a43a593ff28621b145bc841510be06241f7880710aa53143da80cd0f1a008c15782ad2096545c1bf839c825319546cc841528621b141f78189100e10dc13d812910dd09ee13d869c9373213473b499d909a35ea3a5c8db0caa10146cc94310d8a1d643a549298caa366416f823f1251264e4ba807c82b3217c07d8b790d1210140e584f511b619546cc807d27fe465c426815892eb213441b8e9092531954531485f838a101242acf4319d113d642a89931d19101646d89c9080a2b4446d899d1392101427a8cab107233ba27ac6470cde1a0c98b87391d3a) (q (ReplayFast.packedGroup 6 0x2a3454784cf1506274c6d095728d1701ec34442fb861a556c55c4121909a302a065c2fb0242032c41d8bf9087e2fba17dcb9510762e62090cbb910762ef2065cc0b17fa2e642208bf280f702ec33b807b01961a2c09089bd0e7a2bd44fa80bf082a0b7c11f83eb03161f8407983d305f6380a345c0bb00f6032c3ab87470cee1a2a3a3c0bb00f6032c3ab8abb0ce607143a38a270e762c323a3c415154a23b2345c1cf091e2c322a6cfd7018e1d1a090cabb082a0b7c1f588ed0dd623c454c8d39047e00cc0e7835b1da63f5a065ca0b017601ec55d841505be08fc1f5854d131e032c04e892902420e7453e859b28b64de4038943b15dd048603d823f01760b7c20a83eb0a9a24a409084f513aa1a2a494c0bb00f60b7c4ce83eb082a15344c780ef12f5032e05d83eb00f60b7c20a854d131e08fc0e28a271252032c2cd868b902e4de43458aee819724a405d807b07d60b7c20a8abb0a9a263c0e28a2701e2048411f839d063a09f4065804713aa205c34584d493ab28d45674929817601ec1f582df082a15344c781c5144e267411f90eb0e1237fc4a189288a9b08fca9f854c931f02ec03d8415157623b437588f11a720b7c09083eb047e19dc0e7820b159d193e4ea8eb08a9b08fc3278a748417201c9cd8655041508c641b898e80f702ec03d8a4b04621534508873d0f0a1bf437f855107d603ec48b818b082e1d9c1218af309ea24322a8c74f161515361188a4b00f62a4c05d8677011e03ec33981c514c62af4567873d0a9a15424f0c6e707d6380c58381eb0f8217463a7804c8aa31e1400d90eb1b5e536a2a6c53b0a9a210c7294231949601ec05d867704621544508873d051e1e142668a1702b5154603d8a4b152602ec33b8acf0e7a0a3c50d4231811e02ec03d8a4b04621cf41478677039e1cf401283eb273e3f5c2e883c7078210e479f9111073a1a3c2cd89e0851f0fac3398417061a070c54f8e0302ea0a3c0628f468463292c03d8a9301762b4c161855122e208c454d80db085a031405f81950c15154629d855110863a02525c0bb00f62a4c1728ace94372a6c50bc0c7039d284603d8a0b95262b3a501c45b09a9263e4268cf88fa31f442eb497b8e12282c0408929909a32fa0f6c91728bd028e40383eb04e20984051943110360f4c0f681e91a2911b64268d82864b24a42ed40a3900e09c413080a31f05082e011898e80f702ec1f5807b01f6245c10581c528be204c19286df102e3822192c0bb00f603ec48b820b102619dc1f581c514c6517c07f8673064a03f452b86e701fa1e1452b87370dd2176c23684d49027071420b867303160fac2cd882b0f821f1c5878e030d2e1d3ca3081eb16150c9607d867321d6536c3738a1b14ae1cac3c2420b80f602ec07d84170ce6062c48b8e9b07d60b9407e8ad90b3620ac121870d283628440e2945f050a0c9440d8ace8253502457b40a3950e206a03dc0a301760fac03d80e10dbe04a4222859b0ece090c50b412980f61b7c07080a3024202ec1f5812904161d9c121827f050629e427a80bb082e19dc52781ce89eb00941f58f450871082e1f584192b6a1d3c4bd88130d861afc1ce91d7034237c2094c121161d01ee051820b0b3603f45018b0901760fac2098bc700f619dc535848f061a11143c28a570dce232c52580a52362175c2ee84f50a76151c09444f595d213d2525c4f504fa0f1c1bf8ac101c6341c56d8ae89407082c2cd80fd0cee028c9aa878515361cdc0a0895715522ac403c420b8146048405d83eb0cee2c3c589935514062c245258deb2a6a0e741f58deb011e1e1439b873b039e10b433981c3063a038c105827d00820f1c2688add067d292e58b80ba940719dc58e81cf0cee028c05d83eb163a37ac1ce8b1302424bf420b8a03063a292a501c0bb082e19cc0e18175153e19dc05183eb163a37ac1ce8b1302424bf40128f45140607a4525c837149631e258ecb130176028c0908b0f162f0714527c48f149d2c4e05d80a302422c3c338841910561d4c3e086970f092c3e1f580fd1012106421c8ad9073a090c70b4b0d908620dc67d4b0b883225ea584c6e914ad2c1e9bb86e72969293e27a865d149e2b8c52a8ea3113e218c6fb8b01906e337257ec843199d2be68a99175042a459a57bd27f042a4b32579c24320412bc6209886095df135426c85f32b3d2ba652c8a53149d2b8e667882d19a12b6e41b886e95a7210c4268df4865f210c63b40a395a602ec17283eb0cee03f44ce88090ce210642cd882b25fa2b6419786910e2655cc5718adb039e0fac0c581c307a610dc0ba80a304de2a32051c0a306de0a12571d39b159d2b762f987ae95b71a9c0e74ad381760b941e0824315b114fe29f8ad295b303f443b94a495ab4e4c40d864d29892b4e3848a8c95a313dc6714acf909a210c67b4a2785be08fc1f58a26824300ac09080eb8e2e03aa566c79d1af11fae40487ea9597531438148138d7a204a563c47f0dc2175a562c60f297904a66ef81291ad52b0641b8996943753d450d4abf89b2134c360943a8acf159c2834abd974655d4a6d4129858604a255cc30d288a0652118c107042e08c455c86e50e0e1b0c00282290446429a118c231046a429a083d1812562041c85a4ab9a59a436c0839198937b26f40e747d18ace1f4255bc6ed1b71286e50d87609567) (ReplayFast.packedGroup 6 0x552caee463390a2291a2c6c8371a7d0e8e11f80530c460e8a065c545004d01ee065807b064b213463a407b8b1a0c9403d897d0caa19c4481841910561f1c2cd80cb0f1a31946378c1309ee318a2c6c0cb065d0c960658199906e31e2065c07b0196181431686010c6218cc33c8a4f104625f42c681c51ada2ffc7334119906e3342065c07b0066293c338841910561f1c0658119033225f44818655064a25f432a8c1d139a3312192c59b1b2e34246d2884d09ee27546d5419983320af411d83251a76273440f81c5108635b240fc8431a510c964218e668333210c6d641198ce2106441587c70b362f2c426884317de2fc43a7878d12061aa45e08beb09ee2e22065c07b149e00cc065819912fa19540678119064a207c436c84d184d207e35789cd19b10c964be86550ce2240c20c882b0f8e166c3c68325183e30842f48614864b3b6c4e6888d273a325466984f710d9046633884191056166c0198a3f0ce2240c01989bd12fa195430b83ef0a8e1f1c20c86770e9e15443c68923064a04644c743259012073c54f915d07a63d5428f85c9226d066603d8a4f019600cc50582bd05ee08ec2a3859b03320c940e28a17080e230c296c8431ae90c962a389f5080e230c4218d3083330af411d89cd103e1c8466d41198cb2037c08c40cb8ce2106441587c70b3600cc0cc897d1206195419280cb171a1abc5be40cb8ce2240c4e9897d0caa1e3406586590a5a19f44a0888f1db62d8a192c59b00662e7c5d48b83109a13dc5d5878d173906665358199141a0c940e28a7513da1c845bf4a7590862e3a535c8431759293e41b8a4f19a1298e4268dbe949f20dc03d8a4f0a720bdc53193868c2b151c32c861494c7293c4e68cdc949f00cc6304a4b909a333251fc84d18b911062208cdc86970d2c14c425d9db602cc7ec40b587ca1c844008edb016622344499121016a22dc12e4a35908621346de4a239086311250dc52d2bd1285e4218d5e9423210c66d4a0d8cba3b0a505c84318bd27d64218d16912b210c69f443d830a2254a5b440f98aa10f4616429b881e200c14d49e187de201c33984170316158449a864d27262074315872709d2027c050830d2345276e32a897c8b1b18d4316858d12fa34aa4eac78d1b2526f62f48c56937302c467e499d8e6e3e5a4cbcc83129a30c238dc71b0e3e317a4c7c0af0162342a2f6ccdd18f2253462343b38bda17a465c434b86960eca436cc83147e2daa147c1b5051d15361fb854c858b0b14436497b8b8e2832279c80f09e524de2098a228e1f1c3ca09433380660cca494c4c12839220e16f8e3e90f70f6443d483b804a3d1240fc3e31d411ea631a867c8d530fec354407b90a201ea3c6c74f07ea10fc128861110361ccc1e1893b1ff903d64cb881e80f703d43c6807a887f0fd4128881c81eb2144633885101ea282461a8ca50f5232cc21f8ca68f5330d49fe8ea727361b143d48caf1027110465347a98ce21d3c49d89a3194d1d1e2008c2b19a2276c63046ef85763172345c837196503d642880f48c2b19f444181f68b2b312476d8c128a670bc40eb43298b92147a0fbc0b1057a56b20c8c3f50f52206a07aca0901ea06446538c67194a06bc178938900662dbc4eb8c4e81eb306465380f518cd040660c884d0b3646dc6578c8f0f8e1f043a783c3125632a427b8c7d07ea094440d40f580662dbc4e68c4e803300640eb40bb8716319203dcbd70a5a2f62039c1f70092011407a4033817601cc16f83eb047e01ec2ca87570066111470d8524806701cc2ca8757017619dc01982df07d6105421c823f00f614cc19481010a49165603d85950b3604822cac677006601ec2998121017601cc16f8415047e275427a4533817601cc16f83eb082a37ea244c5950fd511762f994ac88a705dc3e5848881d700ac07580528353039c0ccc84317f501ce05d807308a6393403d8677033211742928561101219c40e781a91e81117605d807308a6393403d852505f70b941f595b50b360e72147cbbd1732039c5fe419980f602ec039861508a639340cc85250e5611742a84199817601cc03d84531c9a1494147891701aa01ec05d807305ca105c30a808f088a0bec3398453038a50a40c58e4d0ac220ac39585511026278427a845f0f5a192c0b282390b4a029409a801b0a66066444688bb0dde1a2c203884317a51bbe4218bba8d170a640fd8b6c851f01ec05d80730c2a114c0e28e4d0a4a0b941f5872b0aa20a3c6f887848c2b01ec05d845300e6393430a859b0a49185605d807305ca14fe1f58e0288a701ec2298539906e2e0217dd42705f5114e05d807305ca154439b83eb2b6a166c1ce81eb014601ec4e9867708a625e42ff4453926e421c37f808e864b210c5cb40cb97ea2f345c584f71785028e2cd92fc80e702ec1f580a317461a2c54983250ac219344be9393103a1cbc0ee86ef00e614fc07d93d324c501ce05183250d1602ec1f5864d27261cbc40e81dd0dde25f403d8a930cee2e8c22993d50be6032c0398614864b01ec3458a930cee028c5d180bb0a72166c29f80cb27a655d43398447064914e65d18453284e3dc49ea85ff001601cc4dc40a38cee00cc03d80bb014614e4090453f80f60c3406545398b362c3a090c837024110be0948004814719dc019807b017610bc21b868b1526028c29c80050a7e)))) (q (q (ReplayFast.packedGroup 6 0x1ef4334829b12da209212bcc73081a276c5bd8cd7269230920acc3dd0476056467a82b903ce02cc612939b0e2e2dec4d78256816702ccadc8eda8883321c1328b7a87fb110465683fd004511066569531195a332c5bd8265190e0f5c639840107220b1c21588df111e06fc61288dd2696110462082f11ba9110665684011e9a335a1fec7571ba906e69a5894d19ad056617e8c2519ae39ec76d40238e36188c0ac83fd0046072c0dc8ccd184e31d40688cf90c7e3ae438b81c918862df473580af1136241c57741b981a211041fe802301a207240dc4321826e2de2011c1471d721b141f78647100e105416f823f157603ac4bb80230392072c19087f3125a027453e43fd87fa31746668eb90e2e2df405881cb184e283431f8af287fb03441fe8441906a33421fec0d103920ff46308c2d16ce26cc62a43fd81a207241fe80d1039614bc41a8c2b1702337431f94ca837306e41fec835188d06e641a844118f1056631181b902b232bc1fe8c5d199a191c2a48c75057610043578c270e02395438b839127260fd464446af8a9231d462e8ccd07f64e6c51e8717193a0e2c53a88df116a527c0588b7c8a9331741ec8ccd15220fd41fd8cd90eb21d6c6448c27141a57bc31f889312162df41698f3105a21c5c4958ce287fb2b640acc6f5109e32946338c4f057e1abc38f8c1907f61cbc1788871186a0ff45b7854901620562397cca518ce1abc60c823b1966071c61a8d9516dd1bd64278ca5189e1c7c5b780b10dea306431f8ab11db51bd64278b6f194a0fec0e38a91186a32cc4d98ca687f3057447193670a3d0b7616a82dd16cd06e631188210dea32bc63a8ccd037232bc1ca8c750582100461383db0856237c447946d16f90e960408cc283732ba45be83f90c8e19b41278ea705e232749c986c518861cbc06d838b058e333466c947f129a268c44f934b127622fc46e8ceb074a06e237ac6f5109e3292410c62310422b6a579c89312162bbe7988cd895d320e467c4add81ba336256dc3f915222b6667c883d907232ba410c62307f22a4437a8ca5107a33423a0c3f90e821afc4104ad3a6164cbc25790da903f0e8440f839e95872dbc41c8b808a5f14bc2a48b74954b3064654813d18f91bd637a8812940f136c37184d28f6f0e4c3db494b992a0e2c65340bb8176319a409c84f106a32ca37ac6f50c450b2e1658c67140e2da2165c2c905962dba37ac6470dea0fe4548894b109e204a4a5c84f18cd204e4098c348c47188c38dc07d16f5188e54f871b12962a7c311871b108231745be81cb141a224c4858aa4957b2af4560c0b1015e304255ecb6301662d9a311c71b0c46252a554c1c91871252e4208ccc8c47072c554894b15522df438d8c27278222349a58623105a33e2311c1af0c452ae60f5839c9297072462146238c46252c63a4aa990821c6a534c1c9188d239e0e48b648c47072c55d82df01d608fc20a83eb10123a7c47f87590eb651d43c8804d0c463b9c49682368e371c6c67d8ccf16fe072462289b319b51c6e67b8ccf16fe072c614863f11ce317c38d82d7296e0f8c12e888d075a07249a58a691889239e6678b7f039630a42a48aa918ee239c555c1c91889239e06d82cb015e239c5554aa987d62dfc74f8809199e2aec16f823f039203aca3a8cdb188a2aa464f4a9f953e21144208cae9563224c4858f31194d2aa626f8e290cce03749334aa59e6a336254fccf7109e32c20acc0db02b129a67a68cda9297253466c4849929632cc67c884919f5252e4a5882f107a32c24a5ccaf106633da17ed39b29a619543a783fb0312202420f84730eae0bf2343d1b714d21f5223ac94b0d0d11ce3a78753087d06463e1869f07860642128c80907ea3c941cb91b70e2a1f2434f825103221b24804417b88e611d40bd4245848a009a543c8bb28f92a0e9a68a7587b210045614a6b8cee0062534c74f0eae46dc212818b10121e243c88e93148e0f4a423c3eb108d25fe35581ac85fb1d4c53482fd07862184074897f0491293e4218dcc912b079c15c8e9490630ae4a24458d8b1a20c444a412d884a04b428f4a4b87e23c92523c71904921dac28f455790ee1d843758556930f1e4447f486f872e254a41fd28b04424bc238ec80907e23c94120841f05ea062ca0d81eb03d21a7c0b689ef0a3d1aa637384fc8cb30fc411f871d162118ce1e383b9067517a652e81568203195c32c8e7880f70404525807b0eae0464080c1011dd201ec3ab810101eb20dc07a41018d5220fc56785e90c660bc43198851020117a641f86a90ce600cc56781c50462240c527888f1282213466c8c2719c619642f487a8907f01ec3ab886f107e2144659483f90de20fc03d87570d1521be019807b0eae1aa40e289e1130e20dc66e8c611856196476d888f128221bc3d449e18eae2c324c3c8070ce6062c32689e128621c9c4c346a98d5201ec5238a63906e311a523c75713eb213462146a980f619dc4fa86710846291c41586a9159d293e4268a0c948f01ec3ab89f5846220dc5c0803318c202c42a3865d0c6219dc58681cf27361c5c523886f13ea19f2523cb0d27363a9c362807b0f431e842c54a1783ce0012506cc5d1db6309a4fac941120e27567988cdc931f0b3c4b546a98eb21d6c35481ce88db20dc2364923906e298a461c8371b81207e20d944e8f8f) (q (ReplayFast.packedGroup 6 0xf5422082bb014e2d0c44988b7016a318463c8827170102d60e58abd168622349a5859b11b6198c05a8c49129a315205ac80903962af45a1889712ce224c45b83e708261c847688797016a111417a83972b8a0adc01795d4816b072c55e8b43111a4d2c05a8518814f317c0538a808883034475c8c6118f22e04615871707c608ec15e825c87ab072c55e842707aa0fbc1f484f10c7e067444688972696259c05384410b3613cc33180b51892146476840b5a7ca02d45b345198f36318a05ac187035e103411d80b5132d029e5bf8c7718be0af406d80a689e32af46088c1316c63054614823b057a1e6c31e8cf085730ae412e4441830e318463c8c8d0476103405a42bb9822304c60f811b84760ae469d40b382b2008c059811b05761d5c6599317105a32c21c4c441199d0aee3ab931705e1046e0ac802301664c5c08d82bb199d0a6e52688dd05350aee4228ca48537100416083888237056401180b302364c5c658829b186a329c5b7853118ce037c0e38c19015e0b0c37c429b96de319c14d8ca683731e7c5d2411b82b2008c059931702364c5c15d811b108a06e2214c66717fd06e62018b7f01b60e540dc82c7113e4d2c45f88dd08560e9c14b42bb908a0aea1fec531183d0aee5bf8c45058e071c61489a919b5046e4228c7681771a7c64c40b382b2008c05d82bb0eae02cc6278cb316de046c6588ca71e6a2414487934b112e163c9e093b6823702cc6278b6f059e191c05987571966200c5b78c4f07fa30640c28edb1126225c440811b19462d7c2fa85f7080a32a4330855f174e329a1fec0b3189e2dbc05887571966071c61a8695194d0f6667d8c2b19ba3b6c9238f34816702cc3ab82f19072211467d40b38eae0ff441c86470eae2e0405882d301660b4c3ab83d9038e311c2018395085623749a584f919b90a4e3d183c2816730ac76d8893116e0f641ca8e55075a0a4c059871703ce146215dc75719a220e4652419fa3a623cc3c240bb82b2008c0cf8ca5017620e4668419f8176067c633883918f1067e05d819f19662dbc62789d7194d067e05d819f085220cc5c088b919b9067e178862305e22af405d823b0576067c27880bb0c8e20e461587470e020e4438b8519a72a32320cfc2bb047610045bf8b631702191c31f87011caa200c38b819f27260fd45b542f1838e02ec1788c61185a2d9c735889f10c6492462a42f1817608ec15d82f10a32311caec8c3a8a3302c415d823b09e24e6c38b949f11664d2c73585ec89e333ecaec8cda85e30aec5b281f7aba22dd205dc0bb194a31ac4228ca518a62dcc66786470e9e07dc0e68a5f198a0fd406f857b072232020fbcccf05e20bf428c8c3919260334278934b11ba0e2c53a40bb817607dc4228c6683ef02ec0fb8c4f16de22e4653440b9172307a0fbc845017702ec6278c6716de102c60c8edb112622040fb8ca688172dbc15e80b1196219b417882fd07f6146461a8c8f10e2033420680db0cc629dc2a18a851666156465440bb881631dc6248b690c8e1d3c1ec8a7b016202ec2ca8c13112618fc48581cd14be31b43a983f51e62318c38b892b05a231ba05dcb6905e20bf428c8c2f18ca033420186d72696237405d8c068817102c3a9874f038e14bc311cabd16ce315460882c7134114be297854916fe30a466d8edb268a07da2a4c647087d14be15d84010a9214bc0fb80df150e21f2297cc1f0a5e320a2a4cb6316d614be1c88e54881714bc62f8c2d16ce0b1c0e682fd0a323134066840b150a312c49a8c568a5f14bc0e6451993ba1462297c5490c920aec1ec84010cda1a0c297859b138e17d428c8b7f1982327c05880db0a860e2ca2b81168a930aec1ec8401188a2d9417e939b016230cc38b838b15da527a297c0cd0576100433684f10cc64d2c46e8a750a5e15642a48b7f198202c406d854314ed152617e893513e514be06684f12696237453a889b123e22d445086630c9219b434185dd057610042978b7f19ca02c406d87f10c6e157ca4f94a114ed14be0c382fd07f64e6c0bf88710e2e21e4a4f894b0162039ca178b6d1dfa21ea278c6d7271e2db417e8b7e888320cc66844299066318220bc82d19650ff641c8c608373253466d415980460ff40ac81b9063633cc3ab95ca87bb4f04057889312163cc438b8a73144e1fa218dc23f082a0b941f58e0b0e763a4c30b84f521e106e61fe8ccb18e606e4679831b16f6071461293c1015e0b0c44988812b5a335a18dcccb16f631cc6208cd70537137c333853117fd095e278935e837331cc1fe802302b20b941f58ccb091e382c726873b184a3a4c3168ce10f2e06e420b843916f60e0413280af190e05544a783df027a2244464831b03ca53140b282c31dce551c9f19067042646e20dccc4105ca06e46438a2b088a33d412b8c9a83733934670848f184a066c0dc888c82b31104665815918b633cc5bd879b1da2258c4858f3519ad056601183fd02b20b8c66583ef053607145bd8abd019e0c0c62d91ad08510a6e6208c5b19962dec058815900461d5c67a82cf0d2a335a0acc44118b631cc11d815918822dec15e83fd07ba332c0f380b3038a30920accc7318b6332c0ac8cf30882316c3cd8ed112c622dc4138b7a82b30ff4665802302b2110212bc7bd2bfa335a0accc73081a061c1ee8159193604dc674825719ea) (ReplayFast.packedGroup 6 0x19962268a088cc31eec4c546558f7e2f52090c1210c7a071431fc837185518f6428868a8bbf189cab7412190a22c040908539161a24d41188837139a01ec31a81850cee33446778cb319ce318426f85df05ca094c2fc893f05863ee408141218c7a14941fa9489024118f64e68b0d07ea2a4ca4489228bbf177c67345418cae150231bc425061a1f2c0bb89ee8c4700eca3c460d94363b6a303c253122214a22f6c6350c5e30a47888ce48bab1d5c22745bd8f921f0c1b885628b6b2a3c3b792208b2b00149f08aea8aff08848a8456382b64fac22f8a448a93152484692750442488a2aed0b5217212a485845198a6214621dbc3b728a915262a48215045a427a2a4d2a70426439a297c52f0a92087c11a909c8a934a9410e90e48a6314c451d8ad28a63129c25984b5218d14be97d90bb04424a42295d0db25b612848674519abae436227dc04b08d113d603a817c89e7049ca2644f18dce0132008c6170c3e00420a8c00b02a111ce0b282830d9a0f043eb444d83220fd418287530d0d110639c874f0ea624aa207c23b0f7625ba205c64d10321e9c3d043fda98a0ed41eed43d02b6077c41543d98bfa51921eac7e3246d0ec600b800b213109ee1d885630e7e09ea123c2470e150b2658d886705910ec63ac875b12550c262738026832f223cae681970c0e0c221d4c3a90e5a1cfc193893b0f4620521d4c7590eb60ea21d3d3d928f90e8e39f83a886b755341bf407387f619549d3807286a316d4a0c86d086970efc1e382f90fe50d16541894c860b1d4c3c641918e9e11cca4387c903210b261ef8d8e857f0c1494c8b1a83a307449c1830483a304f43ce81d085330b041ca842a8523157c2f08bb484bb295463680dd185d09666078163182d095e3488706836319843328cd4833b157c2bf4159915e164440c41038cbe5272059c0b30dde32ba059c2c9057e313a053c82b235e1b9c43b87d50b7a53f203fc3f510e1008e0118159016601fc98b80a70eae2b8c0e480a703962aec0d882e501d608fc20a93170206303c5b28c45187618fc1ee4103a62e1d5c0e5819d0572040c416931707d60b943ab841503960674208823f19b64d241ef8c8b0eaa36ec34b84f483630b94075823f082a0fac1d18af1125a0d6c3aa874a833b2e0466e8cfb1856199c06e895c814f4c5c0538ae3014e0fac63581c91872103417280eb16e6036c4048e9f108e33144a6889f117e067464981cb183a4c5c667889b111e2d0c05288630e9e19b40d88cc916161cdc55c816483632a142948cc70ab232d20ced47504720b0c14b40a785ca072498b81cb033a097441680a6833b07240ce81b12752239c61793c1015e224c4408c3b058656b20d8d317155506761729317014e09640ce8257262e0b940ce83e71002061c0d783eb27822234432934b117617b4279894d271e211c3a780db081a325446d81b116160d2c39b8ab92801095e0d78b6917022db45ba91e3081a3a7c423894d0f720e0444f889d117e23440fd835107620a620cec445033a0f9c0d793c1111a4d2c2f6859b11b6198c9c7885b18d906761f3863d16d22dac5ba879b09be199c4a6889b17fe223c4af8257033909666098c1f07aa137c21440a799b6199c05340b5a9de4f92053cb7f185231dc9f280db1136227c44788bf13ce06fc1d38c8b088a0a4464f407f8166056401180a70eae01fc5718c53014e072c60e8b730eae334475c814703921ccc61c8cc50b1e226c4478bcf0f42331a03fc0b302b2008c053875700fe318405a882d18bd02d60e58c110c7e2d9c3ab8c61157a3ae40e48717185a3154a4b858e80ff02cc0ac8023014e072c55e80cf016a01fc12c82bb839209764168c4484b3029c0e580cf157a01fc15c841102060f8c9a48115905a336a081c82d185101fe0e58eb903921c5c03f8b65181e18fc76d889312163cc461d407f9d721c9c03f87550a9101fe2088eb90e2e0fbc03f81470c8e0b8c08a863f07c63b6c4468893112e4d2c4b4890b1a6a37240ae82592692320c06a8103281a097433589c70d06334c2fa844d196d09760f3800284b31044334818710062dd426f860d09f615742958b71104a1ee43dd8b790cd617d42ea411583962d8c60f82cf0d2902d605981590046029c0e58abd0eae2e0461583e313ce224c48583d903961d5c615863f17023ae438b89d4814f029c6298c6b16e60af411d8cc51a762aa2053c0a7039602d408a81c91859045605a842704b2045475c8717084e08ec49983e304ba0af44734259857224cc1a283e304760af412e8721155504560e48c2e816b06bc33480b50cd20aec12c8eb90e2e04542ca888d269613ca08ac4110cd22af408a42598cd206bc05a84110cd2096415dc2b905760d164168c7685774f9444d888f116a3b6c4138c28857320b45bf4259957a201c75c8717022a16546098b6911260f8c1a282cf116e09744b58239126e318a08ac23b0572036c15e93e51136227c45a8881117e0964ae78114857308ec5b183e3057102d66248c5507fa103a053c0b50576072c2208abd0816029c5a1888d11264d2c45b84f3129a13c462a44f398da31947148b6889e325344138b74881730446098b63081630a205ac0b505750ff62988b6687ab0ff45b142bb884e07240e58933185a30bc5b2844107c60af411d8c450e42097205ac1cb157a))) (q (ReplayFast.packedGroup 6 0x18bc2f28a52897712ec619460794d629222f1c5e30c0d14865d7852117211a2e1eb95a08d131cfc396893a8d0f0a44671460d8c6a183233dc84d191119e62d38f43106e30ac338cb4f19cd19a64218c288bb304dc2ec46618dae32544a68c648c1f1eec3df8e148373157c0dc43af875e46da0c1c41907de382c39d8e930c1e2b540c14639904619822eac5d50e1d067631c819c82b319340ac429988020a62165c7690595082e1fb820a8ccb2bf4011465b8566509a2f5c73512f114c62ee853084db00b41364195832a008a1d9c3b30bd518be52c8022815704c40554621943a0552168c3db05a1082e0c4820a860b01bc1824611844e089486d460389ce14422f6c6350c6233fa2efd20b266616ac99042c985e60e1c16445258c52177a21fc9b920323502192c5830a0d0c16aa285970dca1362135d2e70b5e4bd20d4d50b0e0d02862c8832480230c0c00881a90142284c33b84151106073c51c8b0d0eae2b3a0d4c303002210fc3ab843f060a01ec050830300222c345318851126a09ac0d485ed0a4906a613581a914c517b61718444860b10fc1818305002115be20d81ff139111e62088409194110fe567843f00f624d47a180a10ade11e44fa865d1dd219f44a0888f109a1a1a2bec4030812323a21fcacf07ea3d943968651087e0c0c008875b0461155e32b885887471a3c34883a289fb4d0c3ae425184a21ea223cc6350c623072192d1610b260cf2080c65b02010c4624f9322825b184499c40f5807e46ea050c303002204b43ab80a1126a2c32050c303002204b43ab88510d160b8c22280a10606004409687570622518c2d387d31e8619dc2fc80f526650c461818011025a0c163ab951516190abe3aa837112f2162a122c245046d06564f1819510bd09e690485af2631065629d89e2825b04b405085a70606004408d83e9046210840c591b7053e0652096c12d038a046a096c2790142169c18180110842062c1f4812d046246dc15781958eb613f2096c3e90606004422280a10b4e08c440491b70a3e04b43ad8f9f17262c449e881f3067e509449a8ace825b0f1c17a812c81430c0c00881950eae09ac050819500f6565418189e1002106560ca807b08f1065656780a111ae08c20c8c7d10ba5028618180110cee101403d80a103ad05162b08e5c814310840a281490d4a57040ca401181420c140038311002206420d4c83719ce2a14650419194c6169c1188b0d126a3d0c33b85f92b2a03d40c88397088a073c9cd878325de1fe499741918b4e3d0c32b85571132169c7a186030c62294464940118cee073c00889351e82288c052884316fe15f452d40118022169c7a181a90322288c4218b7f19ca15f43178a528353169c7a186770bf200440bf8325144606a40b185d99086327a192c74f13d63a9a008cacf126a004477689f50b4e3d0c33b85f902fe0c94a17816314a618bc64b458d84ba478a2beca0f16fd155e36b8ea316d906a607d914d01b606a2192c0fb229a21341924011883220241f480110aad14964218837196232cc49a819108db32a45428c8e823721444268cae81430ccc08d80a106220c1400388db2b2a332461f8c5905ee2de208dc479014311b418883050bda0c14003807b2b2a19dc05085d90a4a01ecaca80330b1a046c31a86790afa230a2c6c07b2b2a00cc33d88c3160227342bec9c50afa16322ecc5d90aa1046e32e93e5269624fc1298b00814301ecaca80330142210c5fd811b17590286206865d27ca036c44f934b117e218c49f860b0da226f4050860504a5182e15e947c8bdb08c403d8671137600cc206865d0d1228d49f280db04760af49f7446d8622001c236800700f6565451145d98c961eb422f93a1029a073a236c46d0c15149e2038c3288db01ec328897d08d9039e07380db17f514860738bd889bf1f6c3b343259442039c5fc4305860a318a188c00714250c160038325185e210c41b8c7718f224d40c8830518de31945428c70860f0c4457f43018e2a27f216ac2d5189107ee134826702b5001e00381fb06490946489894683f707ec0038c63089a0cba0fdc007033105ce4218c8a81571e4c1804007800e2dac128800710a205cc0fd83330cae31f460a86350bca210c64588d71906320426f80aa84a3001c5b58851000e07ec6258c15139a320a0fdc1c518f905ce003814f906e3232090c62103f500660a78952800f048400c800700660fa4334844d02e61bba0fdc64b0a4216920b9c121236e006400380330dce0fa43348847072e1f543c7818b038a55849e882e5089a0ccc32b8675101205cc52c85e515fa151c33e893f12824e744478307183e4f0466d41738666195c019873d02e6192c31584dd03f6210c66d85ed015507ee2ee8f7d0f0d05ce33b85f91e860b0c968928125a620440fd8c9e815702844888252814314ec06f8526800f071434a807b0a820fa433a84251012062c8db86e7075e13f41e387190e2a291c28f869f049209441cb81732a16520400680a114b253cc35780ab000e13542ec87870cca2dc234ac67513761a54377c84316fd1a560e286751376210c34a46d1908636c22abc5570e2a24da357c0ff16551a5662f8c29139a336a343ca0d199919964c9867d128624fc9ce8cb7060e32d200cc12110a2199433b80190e1d19a6212818b236e21dc373824309f9) (q (ReplayFast.packedGroup 6 0x8fc1218877236918e63238e8e8c3f0a3449b461797ce37741638e208a2f18e43078e3c8a1f494c74f44fd8f225302206c59505c60f3603e8488874f07b424441eb866a18aa0b5c935191103ae20680db074e4e3a049d3bf09f901be67b8b7d19b232746218c27126238a2004c5170776105421c851700561c5c1e683bb001203ac029827f17da024c036806f00e219542d981eb2052143c0b5814382863b143f68ecc82d7187c312943b0dbe05ac3ab858b0ba61f4c7fe450f80561c5c31486170a1d00260c7818b01ee145c0c4800b00de019489180091aba23d228bc2df05c6539c15182df0c7e196431483bb0c2e0f2401587170c9a002c3e3888722c2145c011464d927a193232cc3bb03120f2470f463f85c60a8c16f818f03164d3ca73863e8cab23d432a800b012502a605480930caf0f341dd802b0e2e21a232ac8f5121a050c7628eab04363aba326c8871eb60a3231fc887242e0a3231ed595004518d61f582e528f518c628e85548c5f1b0436387848c5b487c10c90888c1712ac3054007800e381230ac0071631183600389e48c17001c6a54607800e40c22f7c00724a917b600388c08bcb001c62045e3800e316a2f0c007176d17660038d4c8b2b001c6394555800e15522adc00717b9155e00385ee8aa7001c2ad4547800e33822a0c007195914ee0038c868a73001c6744533800e326a298c00719e914b60038c248a43001c6794519800e32f2247c0070aa512260038b7a88e7001c6f14455800e335a21fc0071ae10e161f189c08707037c30540b7816e0e0c1c2821523fa16ac975443d9eea1204268442980ea019c26a4385a51216ac8f44383a5ee085494640b7a47e02dc91d436f86de089c1168eb086df3b1c1128fbe86bb578ca394335901620340264023800e008a199c42323690cbe361870286430ed422a431b8636355c3cc8d5a86371e6c56642fd8a3214c417e8ad309564c4217ec4b72b1d0bde85092b1021e447216ec10922dd09960038d9d059e2f72129d0a1255a12ac9584251820e042c0899056841321141044231821241fa104c8391c1d07b60038264837f1eec32a419d800e2d4a0cac5e1033901f6003807c82e7036c1a8414f800e39fa08dc23f07e219641b7827c8233031c19a874514e50406614819b19c900465cb80111aa1039e53080e6815f28a4290407b85ba2df41698c5c806727ec008c0df01b635d2003c00700f6046a003c011015e214403d8007020200cc0088d54820306bc509807b802200cc33d801100f602be019814e80f700cc003807b00220404a6989db273603342ab871705fa02bc6189595155e0d74640840902c618c42f28ae4820300cc0b940af80662daa03dc0072a8501ce1b88514800f00cc3ab8006806701cc019823080e701cc019863c80e702bc0f6831b0066065401981ed0a72565408c807b060602bc18d80730a8e285a03dc03303da565408c86310a72151c03d8101015e0c6c31f81bf111e250433e8ba11e861934a18871713da2c020ccc3830d1502be019863d015e00cc0cc4195906e3182057c1ed006602bc726848f1d260ccc3cb8678815f00cc1048195015e01ec0e2811914c6151c31882f71742294a057c0330412065431f83df023206fc057883711262254630420ba90a48b40d64209ab2a07b60198b0c832b00cc29c41839d3a56540eb40e781ce2eea0bec23b087902c6033817c806700cc05886770e1e14cc50980b1832a19d40e280330162235c4818ee900f621b47a18541030607b4128833318b107b642686868307060c5bc419581620654aa1841903da08fc3ad820a83db02c401981952a862a749cd8a931dd23a9c1f7830329ea53143758bd1000a2a2c21b8128832b0654019884d2a86336451f80b1060601cc29d8a16832b00cc4268b7c830721341488c0081632b3c019c0b10eae181c0e2830303065654019819504a500ce33a89032b2a0fbc8db86e70eae071401982e5108e3a4c39d820908e607b428f41958cea266c3168903032a01ec2a08f430cfa25044478321183e304460e861518250c8612881bf18a5094e05881830c0e565433a8903038a094c1998b7705222d8a129c67512062d9c5ba807b13a615045b9860d16c5060e0c18607108e0c0c1ce86070162060c42382e506661bbc3a791b7038a1a341b3851f01aa19a450883df0c6a195c57d85e30cca17ac4218cc083071d5c1978607016207143348a0b0dde273450840b18c0e0e14aca8489016201ec61f40b189120c0c30383850852060c19095950cae094c9cd8717032a30ec61680b11871094eaca8c0f087e17b432b894f111e25041298d6b0bca151c3d442538bca094a244c3030c0e0e1421481830642565432e95432736276c0668717032a04dc1aecc4d19263254058c5e50c6202c41ae8f30830700cc0c143218852181c1c2959516da2d9403d832088530e1433b82fd039d0e1637795430eae1a541c2859b11b6155c511832f0852036c20683031416284416781e70a7629dc0528594885318bc50843858c0e10642ec807b0ca61a5407d83ed03120c0c1ce92fd2b6a0adc3c0836d0a5a10a452783850b1a51c2214c65d27ca103406d889f117e0a5ca3e82390da2122429d84dd085114b6296853b1519176646d85d914451a5630380fb05ca28442c6832f0a760b0c8b8462f8a76) (ReplayFast.packedGroup 6 0xe541c68c8e8a3312440d4808f05c60e7c3ab8519010242d228cc53709ef329c41c8cdc89b3020482b44d58212041482343df8ab652ac858849f25bd0f1e085811121e50df6128838e86930724129c7570f1906a60d4839f073a07241d341a9884234e4721823f07720f1c248808f02de05d41228f6b06fa1d5c0e481c7291206a44f98253069106a6a4483df004206a44e3864c87bf4584ae9438fa562428424f92ae86930d242f0425395360944023825286930d241c7859e86fb12440478489010207b43a3825121410c4626c831100310d56317846a80fb12242ea80230f6201f2184c18b0c56027c0e1402189aa008400c42f983060f320fcc5b90c1216da0e8c3f312fd066e25b849f25d5065e2c18a3082874e540aa4019832e14640e48519186e006463f81d118360c240cd8cb90286330c0688cc1168602945b88f0b18a213dc74f80d100461d5c423858d138e16f41c088db292a32420a1c023106a32fcaca81f880330064184814303a2306c0118cb916e22a4c5e78c508287006461b81d118360c246608fef026a0fa428c814319220bd41cb882d17363a7c6614143998220b40e88c1b061233045a180a5198632e45b88bcf150a314465d8841197e1544172899c803324d46608143088a0e5c17a841307d20c240e88c1b1fde2d0c09a80a516061e1ca4087a5105a0be4350837d003209b4138808f031e063401780271b0e29945368be485f3074460d83091686029428c8cc30cda3a7c27f87c90ac5050e0e88c1b0612050c09a8fef126a33020a1c143126a330c0fcc82d1981050e6488519186e271c06888db0dae058c44e88d11d3e1ee433688090c860fa4a6087a505f21e3c19f833b0b4a36bc1c0843706fa45841aa808f07be07e40a1950287bf3a7c373841910120fa43d282f9067e0cec6d784370f8e014cafc43098a32072461b888d26960f7c446934b16e20c2463f85811976166c6488e29196d16064048b710dae4e3c6488c69088a0e5c3ab82a5053e1c24047861e861314642c08cc101a2330c1848835197d160618484f7908232fa1efcc37198613dc5b843098a320c244e383df101e1464446934b11b6072461b8b71271e31a43ab8cc309ef163c65b430987be1464181889112421ef418481d1183619040118cb919761e7c3a5855f169e1c5c2c085dd0896579a184c3090b360f7c4168cc287bf18f466043098612324417981d118360f7c1818891119214641c384f70c2e1ef43d48e588c2f0c246488519111a233c01195950392271c6b488a51cb50c266488519111a233c0e88c1b101e13dc65c81c9138e30dc45288da83a3065c0e58518832f328c4278845197e065c0118e9d1981065e0cb88451981065e60d87cb00460c2428c842715260744202872508021e7430b8be71b46065c44d88df271e301c6b38391084a01fc644479d804614643e58347088217ea392c7cb00460c246ee95150882370c1488dda83a3008c3e58a9318360c242cd8c910e4a2ec46ee8d892a2a11040568dc303a2376a392c02315261e743e5859b19220e2c1848dc718360f6c21588df111e1c945f3819780462a4c6d1888f032e2f3c64489351cad1c963e58c1b07b6008ca4495150e722814220874f076a269ca62872507b90a6e06f829a861320e43e88cc2828b062c33688090be22a840b78175028a0c223e8c757109e32fa3e5c83919851f1e39e87848f7b072c4d347a99e32051a3d3c66b1bc104f6296853b027a151a397c1c303991a8639786a08f474e6caf2951b03ad1e868a391f723fa17b48fc479d858e26da365d13d2ba5146e365851a8f271a0c365c64500451626042808f00d613420efc7650d96077c2c484e508d10c1e17a8413060d1e363c6853088bb19cc2f9845d1f4e2adc519478d905a20d41fc478787d221ba3a5c19b12ca212a37ac071293517663a58c8888e748cc4089234887f0fe4407844e87f314ac29081838306008a1a9c4730bb2037c21f419983320fe41a9426585b20992357c135024111ce06d80dd08e5065e0c283d7015a065a295c07d16f9053e416814e862314ac35783110dea43423afc84119f51d7634989908e971e6c3ce8e8a848f091c15a4747872614ea10ccaa314de086454b4741905a14c2048c2ad01210d6e20d835a8e5f092c3978989015a348a39dc4ef24c24fec2a94695900e1a52399ce2b105a38b22cfc59f00964d42397cac1131117be5be884f106a2f8a2f0c7b302aa02e45e291c68ab74b84973849921690b062f7855b05821782393c73f13fd1c860aa83a123891c7e3818a070e111c6e427884119611c3e621884f18691bbe3a186ee8aff15fc830916d0426457a2bfc57f20a60854828457f845a15fa385c70b2536084c92c470b845a088490c47019526212237ac6af093a4382377c45929050a1e8da884880a3014428e82870c611b4600295bb282e425a357c52b062212cc24d90d2862312dc25a83108d2b2024424452b8a564b6c25c84a3263518c624f86308d1750d4556443b939210ea33ec33f05ea0e7a279c59309e519ee41f90b48cf30e7c4b983a08cef127ca024669936a4bb2332c4c90e1119762d485ab241d19663238740804319644a1875f004100661f881e9003119664a186590956124c8694659a18e127c9814655a67a119c3b28ebe8c9b1a3ca8c463f8782))))) (q (q (q (ReplayFast.packedGroup 6 0x55b4002907f22aa043c45591048b7316e42db82e503ce178a2dcc5a50b6e0b9429683e1081a178c056883126b63c2a2dbc3a70a75169601195950a41168633685588b3f11748714581811e00822b3c5f50ff9156e244866d0bdd13c63c484f086430f04688832083bf19ac0ef92708aaf09145be45559ba20b0c5ed4553a52a4b04107924c892312442aa454f8922155a2a1c4910aa5114624884508a6f1244a1b447d892211f2257c49128a511de2488476891f12442474019895e0062258c4b1003112b625680188103020400c45358a860062294c5370031146629a80188a2f153c00c44ab89560062254c4a9003112d625a8018894b129400c44a389460062250c4a10031127e24f8018893b127400c449b8936006224cc4990031125e24b8018892b125400c44938926006225cc4b9003112de25b8018896712cc00c450d8df6006220bc6f700310f7e20b83de833b1ba40ce4001893a0002183c397060d014624f805081d70af4075450989521cea27dc1090c61136e018860a865f1b9419744d98c720e9a03fc07f074d0b4616982d0841b0cd410644d5905a38d2253c839108a3a0a238c88b2b2206fa231c6c109f5054600b815083bf190c33584630ac24d4437685a12792002c0ef40e7880a034446d401181ce004222ec4a70031113e95892b50eda4aca21fc8350ebd10ce202943111b507be0f785ab0b5247ca20bc65d241a16bc99d440ba3de07bc2d692c887bf481c99185ad265506360c686450c5619bc9f943d98a52006216ac0b305a90e3e03a81cc85ef0fcc0e642dd8de201dc219425180f632ba083c251020e0b74850410d85ee0434a7043499c621354ad590f2848b0b6412242fd800a42d411292b0848b0b6c1618dd683530e7c1ca81a883eb1c7c0df41eb8de21b9401041c187be00620dfc2fd09b600620d4c1a90eee1dd495841a9a5e21dec9594143a736050a0ced4df2a6e0ad202ac4710031000624786151232000402a419b87b200620b7c73d236e1e1437f869f073904f621086e91ed647741a0958a80fb06fc5bc40758ed20d2403a866f09b101d603e834900ea142c39e87390ed21d5426c8421038e448c0cd93ab0386188c56b802080fb01d4282850d00fa00640c58673027a1bf423f837c827b1cd40d4837080eb04f40b794df00ea0714a4d807111da448a03ac13d02de10842ad866f00ea1bd40e1407580ea526a0b7c07d003204f43ab84812a8a551c0b7819d038212240f582e303da0e7473141eb8ed210fa0e0c47f0ce6062c32285f515920cc426d81db08b2140c2e681ea833b05bc03e8019027a12043ab84c3159202f40ce81c90f190676339956703ad05be03e8019027a1204aa395450eae11fc339818b2b8e172c35985cf1b72540c22e84db02de559c3b4848907f207b4407800714f22cea0b7c2e32ace2814227413d833a0b8c09e816f0ed207040e384d8838310840cd81d70cde384a0cec13d02de01f400c8769084206743ab866f0392071c3e98405073e0e5489182950336070ca3c8f211f6e00a450186fd0b2e3d5c0e081bf00b24bd485f860b25c907063e9858105b2145a0cec13d02de1da424481ed0e8e0e743ab84890fa613640ce81c525ea4ae414a851882df1d5c3e9878d05c208fc0a780c510ba1f8403e80190cde076c2ac82af0f661e520a7c421128a390a09ec37d00fa00640e08769029e116c061804309a656042fa848907f207b4407839d0f66001c3a3813d238d053e00c86ff0dfa1da4210814f128a05d40b787810489053e00c81c10ce610840e181db1f5e15a42e985f50be612241fc81ed101e0e743d980070e8e07d40a7924486fb01f400c81c10ce61da40c583110042280c2fa85f30a06142424483f9101e07b41ce87b3000e1d1c7f085c30a8a076a0e0c673084200ec0718bed038506a619a93a283371dac5c980c880fb01f412981c9073d06062b3837080fb01f412981c9072904b620b8cb081e30ecc2ff87b302aa001c09e91ce80fb536403e4087a266044497a407d833601f424881bb038206a43ab81c90c8a06041be838f01e21a0c2ae88070e72545440c840b010e347409685fa8abb1574606883917c11576416884517c50df624890ea830312440c040f1892203c4089810d1faa021c0c0d0eb07bd03c607984911d6a42d40889047010e0f7c9e7855c810f03c407984910316011ca81802721d615a42b2856b010e1b040c041a98eae06a2086c113021a44aa0d4c19b092201f424481a9071e0df43e9819d0b034bd428cc113217d0df603e80f3033607041be84910352021c0dd86c10e0e1b84a6d41a981e606a21bec49107be06a69e794af1cc504b609685da83370aa403e414fa526084c85e4087921219dc0cd92e680fb06a4248876900fa0724aca875707f2236c8ee819d0fa6053c24885fd1dc501f61ca81a909221014210807d091219bc0e18b930a32021c1be45198352108403e84890cde070c202806706fb0e7c28c407d8352124403e91dd06f9156e3b484d987f2203c2ea437d8922023c1cf837c80fb1da403e866f0cea1d041fc407d835210141708395073e01f40d4842103862e4c3b58491011e14643ab81c70fa6518c26c80c909aa4bd228cc1a90922108424487570cde1f4c0df81c325ea42fc908849f25d906a60d482e3072a14643ab8ac2872b) (q (ReplayFast.packedGroup 6 0x36438a836123b5049e01b86f30fed043e118922a81b31e243d780d914e24dda01ac08f006a13340874035811e00dc01a84c70fed00d69158035006e48bc36c86dd246e484c42b94cc806b00dc04784d1245648a4002922f02a2440c01a84ef024e475403088f9272214dc35b88172465049e9148005220613bc01a808f006e48bc033815711f24e4429b84510d7215d491a91a9004600f409381a50c06009a0abc157000a023c23b847d0a3a018c8a9921305664f4a0a8d22b043a23f4497922902ae023c01b922f049646a40d09547046a2fb40a88003074e19ac559424b8aea153a11ac1a12b3508760ab8005011e00dc917806108ee475428e910b22a50766035954682af169c00181570dea48aa0abc5a7000600dc91785ab06324752087c0370fed03663c483a70f6900de0879231000a1dd406c907d049600dc2fa8005021e48c40ab91530212183491594df021e4aaa0abc10f060e036608792310496131491586d5006e17d400184cb245203640028bed22064984475876301de484c0318065010a03fc04e82890392528c0fe40d9849600dc2fa810f01b2000c07783d081b3489c83e810f046a48c201bc24b006e48ac262821c806f0ce49148005021e11bc0108037000603645f6910281b303bc087923124c223ac3b186d524260f4403180ff074e0a24a33839c806f092c2f985a70672043c237802124621b549148005081a454c02e8aad100a23e44809103110a00ec47b921303b2122404291e503da019c0ab874723aa46a49138037023e0e743ff834301b207f2206c5a7021e48c45f69103100a018c20743398496132c10ec21d021e0c1e07792aa84ab0e9c1ce421da0fa001410e91528497092c08792ab021e48c4125907d094a52bc915424b821e48c400284a9093a48a4a0e922a821f043ca45907c821f043c0024121a88e1242087c10f02421a04a1d86bd0d7e356491984730ede33da090c3cd021f0954915849f099248a419c9153086a0c1c0879103049607b437f803100ae1df491986b709da14dc475943508fa169c88591d50b5e48dc914803100ae17e4011864b1eb24d0c20684f1002e002caac8120886b1b74207c0ef2425043e0878306849719fc340824b04aa48ac24f85f5099248a419c91530dfe1bf4207910b23a9103e914803100ae3d44011840d0e721ca428288db041a16bc91b440d89d6025c91492330d6e03bca2d80f90a6e484c03a828911d61b741a1876303f9092e12a922b093e17d42fb84c924520ce48a986ff0dfa1da40188017001601b48ea8307021e440c340867f004613ac1d891a9081a51e41258a930e7a236c91993430b5e1adc02692370a6e1e24477847308e910365378f511d3a03342d79237280e3b5c31592350a0a15e42398ce487630684af143078ed20c1a19cc76902120c1e26d877d24650956261871120fa00142558231aa4248a210ec1090911080e8739337093e4ca20fbc9ad03ee4ba42d792f883ef16ac33441ad8a522df206dc20527cd026604c848905ca0b8c15b81c916d22d940fb8b668133095401181ad0c8a026433586830bea02040d680990046191433586830bea023c20681c92b2a0b9417180fb20ba14a460f8cdb1162315204cc0232b2a236c206809901b606b40e482e505c60874209840f05ea0fa41cb852504061694118825d07621e1c19c859d1199080e20682e505c60c1c89182e3060e2bfc1018447072e0fa420981ad00460b9417a86450a4a145417a87290e6a02eca4c8a7e881f322c6318c151b8a312a10ec0990046565420681ad03920b9417180fb02fe236c12c84372296451c10e80a5021e413c58a80031ee208448a1421da1da0a5489193d5043909660b18259193e31946e28c4c843b413c8a18437043a451a12ec7492246235204cc09904ab06b40e482e304b902660d681cb01b6008c0d681c90c8a565417282e304aa10d43bf874f03e230b404c8c45186230bc60790010a4e43ba04ccfcf0132145212ac023035a0724322959505ca0b8c15b840f11b619ac4e38683187a17d412a85a11a89095612a8d031aea18ec2dcc52912a1103e01181ad03920b8caca82e5081d16960bf874928e626fa207c2b7081e09542d0c82d1a8d095612a882d1a090956785888d185e30ec62388bb047628b2118d1612952022446640db886e06b40e482e301f616943cd82e305ca008c0d685b90462036caca85cb11b6198c18182b703ce0e4c8c09189105a1ecc2d08c6118aa0d1c2fb82548b43362c6c885a10a51172e11885b90b4a0c0c01181ad03921914aca82e505c619ac4e386830f6617d407d808f0f36172c06dc0db01ba079c6c545cba0ca08a48c44231804606b40e482e505c608c42d2879b004606b4172830306da56544e387b3072649122dcc5a500460b940d6830306da0724aca84370b721e6c1c985cb248a271c3d945cb85c60b9401181ad039210dc2dc823186060db41c980fb000a000c11891548b73079c61645a580460b940d6830306da0724aca82e301f6004421b8c5f07262692207cd511a8a36142078d74881b072c0d64255810214a475d41ad8b4a16dc1f0840d00460b9415b85b9038a194c1f685cb035a02942f185e50476079c06d8255277622ca2e5c2e50b720fb42db83030046194c10581c5081a0b8c2f185e503ce036c21b874722aa) (ReplayFast.packedGroup 6 0x70cb02818d03220b840478c610102433c0568055209233bc3c0817706f906465c085290046053c62380b525624b0c02a8cef02ee0184a8a839a831b053c6238b81016a00fa0b3cb81011e0e9482e4157816a213c659414f829e318405a8023152601820a7c0b5029e01820a8c0b500c1053e66e80b51966100c5c084f926962374603812d0273213c67c412d816a32cc01195150722323205ac02319ba04b46308139188e02d467d959502a233e205accdd029e04e4623866718f204b46308531039630ac3208b81016a52da0a7c12d18c233740a78cf902720544623414f829e1c5c29881cb185604b463083e319ba008c0e49595188e33ec5c086670c8202b4a5b80dd111a224c9a588b7036e0eb4167825a829f04b46308cdd0a62072c61580231d7233ec3208139188e199c5c0814f296e037467c888d05c64d2c0db8479088a32341b682cf010d04b62988a6902ce0b7c0ab83eb047e09fc0f28a73014a14c45c081cb1856008c5498cfb07ce337433380dd168622344488abb269623241c081b7075611e42d9812d062a32320b3c16719ba04e4623866718f2055c0118531152633ec1f581cb18562e049f2889b111e2d0c05282830486137c07e416785ca03f20abc0230e7a33e40ab8cdc82cb13142618f9a82af04e4623802302a23184549843e82a32e040a7c531039630ac1f1853d01ba02b416b86f92a0a3c9c67d83ad10fe36dc75c4139839214c2096c023152633ec2d9879b1919049e60c80ad16dd044e1da954081e7145c28c8b74810f079c06c407b8e9e1a32036c1130ee6136a030c2f10259013e128807b16de0b5c627403f81e6013c3ab802305b20b3c627885d025900967eb80228027004c1608265047e00940a781d4804b00940098060804b004c303826505820adc012893d05020432012c23f0c0e0034005809d086a05844c0827c802700fc009802500da551c043406d873e01b208fc0c3021603de2ef82790b5a16a490240c3818603dc2d685af232503de55a914880db004c0328025080a00fc1ca806c804b19ac01285f50f25004e0128319023e0e7c009404f85b20b6c6574013807e004c202839501ed00fe1cf804f002600fc21182b7034208fc093819d080a0c643ab8395021a42d4973910b23f216bc97a8f9f287603bc41f4127809e0c64012811f856e17d4182839f0026085a027c03f0eae068411f82b708461d6c9f3893d0cb64d041cc953f02c22fb40b294fb07a100fe0d0866d004a0adc1228559023e03fc01f8307073e0e540279180807f2cac28f803b007e4dac3958164823f19b497e80250ab20adc1cf804f042d01b63e9806d2316042c97a40f78fa601b497a4087872a0e7c20287d300da021a027c395073e013c00940c3a32a467c2d5914e80db0b64307401380da004c030c11f0045004e18c806d00c2009400980230bee115c2698071012e03dc07c40138632009403085f70c8601b404b82b702a2008c22b80c509a6281c0df80711532009c4f88565002657ac0c694c32ad2097a030c06100db0adc1ca810c80c3008c08f80c3072a044c0118025216e03cc03090b1037e281c0368319081a049c9fc857281e70b641618c6680c3140c01284590226018485b8eb50632025c0368027031a15ac097856920e210142d690bf0ae20c9c3ec406d822642dc18c802500da01c40799071062242cc0e685ab018e10140d0866b158e0642061c0230632009415b83950272047c2648f8b0f0a054412280c7018603cc0e6413980460c6408980252162047c2fa8405027201b403883b120e2008485990690b5e42fc3e98f9f0dc2068454987031f821d5c85e857902ad04e608f80610632025c01380c31d35047e7af826481870c6401285f5081a0544549884905661d6c199955d22e5018606280c30b0e0e3c0a8404f8222009415b804f099e086c1e3806502c2441407f82b30271013e011810b004a0d845f6803b2a8e460c47b804f00d6019c1d8916922fe451c89f86dd0b56047c030840511fa175ca46892f02ce092c2a781af22fa15dc0e6845923124e640638e9d02a10d8608883c7225a24f4032954b008243f4894857505b232a210dc4cf02162fb401d918511ee086c8b44025804a008a140c3a70731075e317905e804b0e5404782b7004a0b04132823f081e075a012c395011e0adc322802502a2091411f87090d2a0e7c1b0840f021a03140e6818b0cde04f435283110042140ca8185450501111e06381cc886b043408d8398881f1534063810c881b025c07bc07501ed0096012824d85b20b3c6274025856e0e54047840d07320434063873d144a009418c90eb039a19bc04090b521663acc24d849d092642dc85c90b1049a53b2206c2b70f8e1b7c383839f145d0f56210866f27790c6615b831886c30adc54d824502a208fc0a781cd0673031c011414f856e10840a781c327ce19bc1d386070732041a18cc39f072a041a183c2d914510a4e04e8a9a846b435c24990de84630a4c26c421d8e9e02ea0d2d1dd004106860a887570b0d055e16c855482a30b6416d82cf1b3d049e16c82db1c6d043e08784b508ba428a087d0a700324af206cc037245e00d483e80d90972128c00c810f2461036601b922f07aa00dc91794cd024e48c43708037245e29bc7a880230fde48d435f87892ad201341b884e51eb2))) (q (ReplayFast.packedGroup 6 0xac08a807b0132008c073814f02a23b940e4875701f61634aca81cb02fe198412c889b2292452c8a2888f00aa04445a18c1e82a3008c3228131068e177474f87b90ea61d3c3ab84190cda56540e481cb084e17ac2ac821d009a08340a88fcf07d236ea0a7c02303921d5c07d858d068e3a7c20c882301321cf442387c7014e54f4a4585eb09862a6c10e92fd00f20e740548a19058903ae01187570cda208c5bf80eb0e7a029c2f58559043a33941a88c9e822b008c015959501aa06c408a814f0822236c3dd815716fe25c42c74157905a03520a7c0d5004600acaca82bb00f504ee01d8588822b03540158023010f565408a402b80f600ac037808701aa0344069c84119b5021e41a806e805701ec0e4806f0396021c069802b18be034409240d380f60724043806f01a604ec32f812505ae14f40e580d118523114056891c810f2104037407b879a055c29082530b2a1d042db8809029e178c11d807b0a66055c29083e51002115429c802306060bcc3cd838727ea17940c581c50cea46dc2968f9f28ee1d4c0c282c90faa0c2c2a3878f118a192c31586af062d01ee0ab8521029e11541e6809900f616543ab874080f7178c24482bd01be01ec222853b0bc6008c32983ed0416021a03dc489079a008c29681cf0c82254429485eb00f61d020abc0232b2a0f320a7c023029e14843288e0b0799053e1f5853908aa008c1e680990e821d3cada87570b2a053c222853b09121e6c1618157075e05bc0cd41578046026424487570b2a0b0c22a80df0ea61d3c20c873d039e03ec06383dd22f1053e1e680990e820fac12a95b481d7311463b80eb18bd04ee0738124826f08644d5899e826355240f84125906a0352069c835108203540688b7e81671e2481b406f80de32bc295802319b2034c05980d5024a109454991b5138601fc62e87b9184e32245be804f015a0e441688ce30262066464e827b18ea037c2bd4131939e14a2069ccd900de32bc62180d3107201bc657852b004603540928a9318ba166c64e838b068a31d4211875b06661d641d489c30d1224ac6448ad1184d034e6218cd900de33ac05980d5024a034c64e8a85026e05ac67140d3804614ac037812515263174657841f138601fc6138c891c9e1a1c13d8c74816720f4037c06f0a56072c6138131188633645be802b0b1e317444d80ad111e22d45a18bcf19ee338c0a38eb90f561c5c4c78c8880df14ac0e4852b0396309c06a80d119ee19044008e9f0f72008c5be866d016633ac0c289f7188600ac037866318ba1f0c6e28f0b18ea2234448832726964e74493892119b2059c3568f2d03660eac0af83d92ace17dc2ee8ce30abe040c3cc81950b6208f427084e3027605ea059c0b319c6034c29581cb184e18ec5be8131188600ac62e94b7111a4d2c0b38d348263072429540d38a5603542cd81c900df14ac5be80d10396309c0158c5d015a01ba059c9c70a55014e05982d518cd00ae0d0866d1012008c32281cd08323a7c1f586e70056014cab385f70bea039c0a790ff0c56034c3c7873081a719b440486450c5652a4a03878f08b204c4069414f804619b4ab385f50bee177474f87b907d610640d1843902ae309c0a78687072e32220d1c629004619b4ab38645086e0d7c28a94a904de132c26481a280a700ac0d081cd1d3e1b9c41194f5014d00ae0d081cd1d3e1b9c1f588230046014c05387170e6200ac4c34053839a0b7c55d81a11d3e19b40118a932ace17d40f2800911da0d9402980a502ae01ba0f2c23f07d63a7c40488ff28ea13f20dbc23f0836229c2f441a180462a4c0c8c0d5106a20b467b416798862b745be412599ee211465740a781aa008c0538c9902ce07340928757108e026407d858d06ca1f1c0478daf0589049601180d50cda029c2cd8c990f921f0c0928167039a0fac8ee863f0322111413f870903a616020c8c2df086e2654137858d011e1c24391416799321f0c3e4859b0cda031c092c6450d06158c2fd40a781aa008c336864502ce029c0e68fd7018e1a0c0ad81250b2644f41cf808f25fa3e6a053c16701aa10640c888470e12035433692fd011e008c3228683051a029a0c8c0d502ce008c21b839d011e4bf40c880fb0b1a0b120c8ce9f0c8a19b4341953d25fa023c20c81e91b5e06420cec58d10e506463e380fb014e3b2443b807914cd059e06a80231526108c3ab823f0646073455d82df07d629cc13f80a500de055c50c839c82af00ac3b8876f1f6505460ab8151126630f462281b918610546204816302a1055e60b8c97193e06e463d41519e36569c44d8b7718ae30847e98ce4829f32746218ceb0a96338a09cc259285d04b61658556822f1bd4469851e81ab02d4030812d029e311c66e813902a202d46598b810a62071c61580d500462a4c63082d3015a254408b86050c0218ec43e8ce7273a271c291805519dd04e605a8cb30272053c6238531038e30ac3378157004505465c0814f188e14c40e38c2b0cde008c0a88cdd0a7a33e40abd5150ace559c5028559191a33bc2ee87970ce105465c0852919b904b6096815719f104b60b3812d02a1059e298814f188e19bc05a8023038e30ac0ab8cf92ace059c2ac85f519ce33bc1488c8d031b545403041678a62053c623866f0046055c67c9567038e30ac5c08cdd0a52059c06f8c790842) (q (ReplayFast.packedGroup 6 0x1a125c649000d09163238006847b1914003423b800e1c3405d4239800e008c3b48a9f106a1cfc39680bb01a908d633f80068437001c3758645028257dc0264217938e001a0fac3252679071e852908f0297018c36e81fc8183001c32286df01c24d0c3b04093800e191436f80928157001c8da855c809309345b382cd16dd0096024802480d70b840d040498156052c1fb806b047e012420d8a5d0181012600380ab0396071c0a583f700d608fc0c485970d364764150952d009102ae00381cb038e0fdc0c483cb10120f14a9680aa829701ac1fb818903fe0094011861304360682060c9750db60fdc11f821702961882055c23f12ee0f4c0168855109101ae01186130342001c0118613023e01ac06083f70312202433688ff064602ac3a1850703e9086e0038333280623fa10cc7b302fe2f14a179200823f047c0128023047e0fdc063804984fa012410b411f823e00944d88007004a0b8408f87090bee0fdca5d823f102e0a1208fc1cb01820e640358f9b03a609c413780db82b6008a035c00700d6023c2fb93b1004901ae00380c103960fdc32481890432086c20280db05c20e648f286b500d627cc0fb8a1f0341036e00380c107ee08fc0e380db06720c8207bc11f01ee1de45be421b800e19243fa4219800e071cab54119880a05fc3e981f68183030408c80228183030401241d5816e08ac10891ea836f2a5c5a58ec68183062411f841b07ee21840e583a1036e030402481d5050a008c3a1869d109106de0e583a108360fdc0c48219036e51bc1e583748433001c0e580230c26106c14380c7031208fc20d83f710c21b9c3988562842f08fc93c937083db274400341d58b161cdc72041cb8396001a0d7c1d501b206bc7ab41d58b4608bc4c241af842208a4847418787a2232c7314183837e037e8b092aa815b1474077916e80f749f410990a2800f12241e68769000e17941fc818301be1d02003c023079a06bc00384410a4202b40c385e303da0f340d782fb00f5061e0d78023079a001c22085211002061c1f2845501ba21142a0807b0b361d5c1d385330b2a14ec20482bd1be506be0ea81af0046179c1e6412180e24f2a04fc121095d025e04f80971199083e1c48732841712d422e9081041e424a0fcc4170bb107be25a849b08ba43020b7c16f03de405425c8ebc83df12d42598ec482df05bc76041e9884a01fa0f3c23f21d60ad20eac7410a41001e0ea802b0ed20fe41d3880f03aa1d5c2a8802301321ecc00385eb03ce122407d83b30bfe0d4c8ce41d583aa079e0c180de83cb4fec29b41dfa23a4ac4082916e839f202433a862a838b071c0e282f90a82148406f883301a906560f7840a82fb05f40ca41b58c8a10c20d9d527095d06c62d791ec8333066495e4033836a20b401941a380662114514419b83364c2486184a325fd066e0cd801909324c620cdd0cf092a43620cac1952619065e0cb8b7c8333429c24c92c2832f213c5f04195a63a126486e417d82fa124c24f90c882fb4c1425590d482f719f41d0416fa02212dc812416ba0de1274835416782d6059c25584a9217105ae97090b509624bc20b3d0b1096e4b8a0afd5150882522450287390e9e0ff20abcae718cd05468f09077042647aa08bc117263e437c24c930e829f1d74a0f4145a66a12ac8724139895212c486e4135895612d49894127a98a524a08bc117260e127c8654117895608d208ad2f5217e127c976410f8d5220aa080c10f257e4b2c25590a881e3049c62740eb822a037e1e680551002122406f83a70a760f8407884530a660bcc07581c501321d5c29685950c82101c0be853f0bc503c61d380df004603ac0e2809901e217ac2a840eb815a015206fc055005602b6422854080ab2dfc02a8c8b0a42008c66d80ad00de07241a387571962071c63b83d70722100416380df0856237446f939d111e04042f885f707b233b2056c1150a4101565bf81390a42051467285f701d6317c09a802b19620b4c0e38c29015a33b438d91b700de045c3ab8cdb18ee14a402a80df258644d48c891232a21051629081c7185204d40158cb101d6317c5e7888d11761c6c037875719b631dc20083828273146c290413581d6317c29081c7185220240c580230c6e327c5bf81c919620e2c46388df111e2f3c1c28ce5026a17c42b081452afe077a075c52101d601bc08ac1c90e3503ae07591b70f722dfc31b8c9f0a42071c61481c90eae32c463b8cdb07b60a6a075c3f10a42071c6148425031600ac65883db0e3646dc0378b7f0d521d5c11c8cdb18ee037c20082c7052e22fc4718298814f00ac052cc350e1e008c5708845188900ae011807b039600ac0e480992b2a045407387570b1a03ec0528c3b181e31145b28c2f0c82029c6168151057a16e2053c757004607246178b651d3e208c39e8847014e17acab0821d09750296015802300f604540e487570b1a039caca809901d6008c03d802b022a0d1c3ab8823013207240e5814f16ea2d8c5b4894d1136223c052873d0f8e029c2648d3c814b008c03d802b022a072c0a78b6316ea1d5c5b4894d1136223c5a180a5113a4e2c1a385dd1d3e1ee40739595013207240a885fb00aa16f409c81f8829f008c03d802b022a0d1c32280e71d3e02640e5814f02a217ec0ab821d0fbe16f439a845f1a261e140cb88bc82af) (ReplayFast.packedGroup 6 0x17240ac817d02ea05a427981910392051ca488764832305a440381cd073e0e540c581bb0692141c17280b9066505f62e480a1057646dc16081cd073e0efc1da82970d96277a0bac0a1029a4fdc041817d29224cf44a281750322066604c878482fb07240dd81758aba0e7c1ca834882b344f423384651c1a002ca48868f0b2e07248db839f041d020e050814d008e11ac3498c03207a140c18b814f0b92056404187ea82b302840a6913d062e3a9481e8503008e11ac34786931806534445787a3029e05640ba85c30312195c0f881cd013206820bac3cb078a0ef419f839d061e08240ba8439013206420bac39d072a27a47f04159831605d40e781c90b2e0e7c165414f814217ea0a6d40b2c0a0082086c10d1d8e12a475b410d896e12ac7f840a1814209e401540a184ca04347b38265029e0e8405081cd07e605341cf82f5126a0434384833f0f5a087403040a1821a09e41329591029e0e8449a839f04ca043438480a1011e05640cc8757236e08743c08daf0d7a1afc00c81171022006c0be803f1a5a2f820ccc14f074224d40304159829e0e8449a831f236e01820a7c10d014209940478279029e12340f581c129261fc408b414f84ca043438480a1011e09e40ac81c10f6e0e5417a8261039a10740d293e9029e507c3ab87812af2161c0cc426184ca40b436f9492834b0284132808f02b207043db839505ea04343848279083a4fa40a7941f0eae1e04abc858702f90566132810d04f25642086c265011e028413c81a4814309e401585830b220994047825b00460284403893502b21e8c502881d07421edc2808b1f077618ac086855a8143008c2c980a11fae06241a7858304f2018440482590a0e00bc3ab8fe48143008c22f834f04f2160c132808f04b602840e983a100c207340c581cf236e139437380bb005e1d5c1038f9a8143164c2c8827904c20e7c050863307e20cec1df83c900c20d6e12c810e84c3008c22f834f0b26160c2c882f506b60cfc8b083611092458401682610f8d0d8638e81cc86b7096c1dd806104b253f405d4351a16a42cc24e90b8869f099409a420f841e157429a8a8e84c357d48b08f4104c20d1e52581cc8597023c192855d0a522a3a14dc23b1091047607e811d06b50a2e0be8198822b1b04a90941f0229095e1228d58834708bc111908082fb05f424984ab214905f6851849f25750516404862b29fa27e405d813988b2056a02cc83901a9006600c817d00b204d63608f6080b3006402c90d521ba1274872405980b212dc24f932680b34cd4252931c805f00ac54f401980320a6c09c8144803300bc14d80590dc60d049e7959104fa04d4129828b003104d622581350b3d006686e80192bc100be14d844b01b600bc128959104fa0a6c1a385bb0c561b8c3848ec9279e002c1a094af0896095c9a181a3057602640e584df11da033a0d1d3cf0dc65644017825104fa0a6c1a385bb0c56095c1a88ec903460b2c03041a3a79e01643719591005e094413e829b068e16ec315825706a20d041a781a312f601821a7d0630956466a12bc01504ae13a2145c24b047a3b9a02cc059047a008a02cc0230e124f3cac8827d0dc60d0488794af0536112c143815b26863b24145835100b10a2e25592a104261c1c361800480b30164831909d20f20d3c1b0859b05961e04856828b18c90d86005801506a7157404c81cb09be23b40644351801600549cd8a9301910d1e76584ab20350a6ea57834706a22634297913d003e3a6414d91dc86a30d441a3d4af068e0d4c98a929706c21b8c38343618d86084c9274353868e432487283518d821b8c1a8848b08d10d4611e86c12b224f3c13e800b08d609e41294347868e43241a890e3096643721a8d1dd04f244f437994af13190d1e1a384b9096e4cc425b91dd04f244f41168004868f12dc986433387421edc39091c3093a47020b5c16b20d90c9625384d51c650c8e252849d20d90c8620d824686330e844e4839e862f096c11e903c828709140a143138606085c779430391e6119418984670d1e122c18842f386060bca18ac23d0617144430d825283df023c0cdc19b03de066c18590c509264342185c19b093e12ac980430594422df2067c0c9019e026c16d4303860a12cc1814305860a126c22e9302860b0c14985430784fa094a182c49526350c0e17984a1095a4bfa17dc54304174fec35d41018202006c1059086835b14640d6418f847a063c9b742f98d8a4e62084c6d10afe0414084904d2082085482141838b0e060a179c2f326124c0424e931085e70bcc98c8497265d0bce24984a92645025e6d49492800f025c00341b5836a001a178c659000d0b969cb800685c70f54003421d843a001a16ec2dd000d0b6ea548006817702ec00340e781ce001a16cc7a7000d0b5e377800685ab18fc00342d39386001a167c50f000d0b366a7800685970ccc00342c9947a001a163ca91000d0b0e2ac8006858346d400342bd868e001a15dce9f000d0ade597800685433c14003429ba6a2001a14cd5e7000d051e0a38006852f577c0034287aace001a142cc99000d0a0e75c800685034c5c003424f849e001a068c0d1000d09fe466800684fb19ac00342798be2001a132c5f7000d097e2fa800684b7190c00342598cda001a12ac66f000d07260e4800684a71a0c00342518d02)))) (q (q (ReplayFast.packedGroup 6 0x1dec3bb90da82a308f419a93ab009a005c272956481671e8c17280b282673e1c0a885ad21d24aa4109927681c30a3c008882f0609026e3d98bc524ea4b5c11290e6810f021c06a815d02a60264099875701360aec06885fb0aa23b2431781c9012f023c07d80e90042004404b80e1022e204400c415d82a6085c0154153994e008c0a98b75108a336c74e84410502545460f8cd318aa0b44641415381aa021e04381c902b9021e0a98023010e07320aec839194d054e0118e9d10460642099c023026608f40ac802b026600f427b4133826609f40a2c287004504ce099959103de04cc0a2825504a60a1c1654145826600ac09c93f104a609641924139859a09540e68e9d07f61d4423181d7052d04ce015813304aa073412c80231d3a0c92099c253050e096c06d830311160bca081c02b039903e612a828681d303a407c918f0932464207cc49f09564632074d05d20b6124c82c40e7802a3da206dc1bf06260c4205ec2f115960d32053c51d228d01e601e802300ab3a74030403d807a026c02a839b00f2087439a802280ab00f403c87570efe1d4c3be81870146537c5e3820700421b1c10e403d80f2096416187570646097c05391b7084a1dfc22683af0efa0be402a821d0bd61b1c3648021007a0cf41b380ff038500f63a781c5007a2224ad7801d02f1015605e8259058601e4053844d236e1d4c191825f038a062c04d88091f3e1f54a35878f047a18ac07384dd072a015205ec25900f2029c8db87530e9e0c8c12f842503161cf41f88697021e1e3c1208178814f0c8c12f809b00f20964161875700461cd439e8739043a039c05e80a70cc24d2c46e80db08da21144aa40db8afa036c603846c81b7061462f40bd942a2d9c4ec8b6f16d20d145ba409b804600ac12f82bc80f31d5c05e82590dfe087448a82c300f207148db84250f021d3c27881e312761e8c0e4839f072a026c0e18e9b122e24f40a9936d121a06ba04dd36b172606944a2810726da178203cc0bd0dfe087404d807900560e5203cc259017a1bfc10e809b02fe01e406d839f23fe47e40e6824b04a6132426791f520e201b43c091ec81b702f437f802b013705642a893f080f302f437e815d00f2097c0ac82d90f82098404c93f080f302f407c802b01d2036c0ae8757017a1bfc10e89150dfa008c11e82bd05b64d0c26784c32a5a073404d804d00f204cc49240f98eae03ea06dc0bd01b603a62648322817b1d5c19180e9020602f407d80f902720d2426580da827303e43c28757017a03ec08180e90646097c04c87530e9e09641618023047a06d40af815b0272073425e84cb017605fc10c81d1040e01e207cc785020602643a78023027202ec1ca40bd82061e14191809904b20b0c3ab818b236e051405e8395020609640a2874f064609448db818b0ea6097c3ab82c30f0a02f47cf820d09ba1f543c487a3038a039c04c8055084a09640a281c30f0a1d5c1918251101246dc12f82c31d36501c18480f900ca1d4c081818b017a1f543c88a9501d209b47cd4145884a46dc0e2818b020603a4191878501321d4c3a7825905861d5c0a2828100460b5c0ad93d30176013426584f3072a1e441a4826d02c505e60c58259101213a40bc41639df217820a2c78501321d5c17341038f0a02643ab810305cd04ce349856b05fe02ec099410386721e1404c81cd0f0a098c139826f05020c8c12f87530e9e09641618809031646dc21294cf06b61e443d986a7009a54447838ee681d31e1404c8757020603a40c582e704c619e2074c78501d24e6c0a240e98f0a1d5c07d81030646097c073809904b2008c2c680a7039a0a740d380c701d20ccc1cd817f021e20a419f914f02c60cea19fc7bf0677323c4228c9e86672024a3a8284828b02640e641038f0a02643ab839f05ce087416b8022817b107c12f82590386094474d9407028902be0088845015d015602a8185020602f44228c188207211464740bd820602f20c2c845189d040e320818510023c2c1ff888d194e040c6544323857a008a18bc255039905d67c3817509720542104c70b04110c3e0b586d08597096c479420384060b2c252849d21bd0b2e86b84b7263d0a4e0939515012d09863c286ff0ba108c63e986e70f9e1e441ba420f84620b92104cecf210507c6955844903e2420c24e908883e3127c38541eb84aa070a0e7c611214e08b496641bb831606241ae41a5972605fc0e2942482fb15b4a81417984a218aa0bad07520e612b483b417184f206fa0b4c4e509ce01342428026801303ec1f5800905be05a440b8d0e82d308fc16f84151106205c41d415984fa097c129414d8e620a62041c35101064b9c25b92ea8107129424f92f0809702840a6913d27ee020c0ac814f0b8e05f40258169039605d40b5c55d0a520c92025c17d029a4fdc0a780a10106171c0bc8171009605ac0bb913d02ea44f40d2851700de07340cc8099267a22bc14941a581721e1c0e6417d829a4fdc0a785c70142020c0bc8171009605ac0ac913d010203540be80b90f0e20e45b7417d82d2072c5bf80bd908a2dba025c93909e6277c02586ab017a05f20c8c1cb00c105d686d80050da208ac1b1835082d705ac0ba91cb093e47320bed33d036905d60b58323096e47220acc0830b36053a041c0a10bf608d41288083029a4fdc05085c70b7e) (q (ReplayFast.packedGroup 6 0x9f416e95371f3604245be843702fd032e07c81cc8117040403b801d009a007c13f94330c36189c04582870de213140b28177073e0e8445480be8117040403b815b003a013400f873101160c54262816502ee05e2045c23d02b2537a039c21524f9013637184bf29f6056a00ec0770202007425f84c30629007603b810101161164013847f0de20072013c23d009a1394039401d820205340458929003e3e6c1d0839f0556115c22c8077097a0a843d7845b047a0074a1e843102a21bb42418853039a10740b68318803b04040a6808b1252007c7cd839f07420bd404a82ab08ae116403b84bd05421ebc22d850106e21bb42418027003a15b4283825509ea0c6410083c11f25009e7cd83a1012a0aac013885301960c5c28340cb873e04bc09583b702f5022e03b815b0e6a255a03bc1d900ed022617d8553042a089c93e4077820201dc09980cb011602241738185037e11642c54185811604cc04482e7020201dc01e80cb003e028425e825f29be3e6c1cf83a108360bd4a8a818527b6162a0c2d4df0f5e36a43ae93ab08520dfa0c1c03d0ab902260808077007a04cc065808b003e057c1d095150112097ca6f92ab027709342ae408980ee04cc065808b020206fc22c858b1746060a03bc101003e022c065813302760bbc03b825f29be02fa03bc1010196007c0458133027606fc281845906620bbc0af823d02f20b74a6f80770de22e8c55388f1011215140ed945b2b8207320bcc2ef030a4aaa09dc4c1098a04ea099c1d90202032c0a6801f0266097ca6f8f9b02ef10dc05f414d807a026437482af14ad04ce065808b003e04040df845708b2142c14187af037e142c141823d03960724891828702b20b749d688db04ba15243f68132824308f409040cb820212fc371823d0196048602693430e521c0a076c2dd050d032e26184bf018b1af414c408b8202022c06286e309860532062c1d90116007c080823d037e028412f94df018a4d0c065803d05021ba402687671e0e3bac3d940cb812a3e6c15580bf086e098c139881f05d9031613b873d017f05fc0374095836e272c54482131f31022e494801f020212fc11e80c5017e12f422c85030112537c1558457011601c4241804d02a2090c12c809511da18d407e409584aa111a045c929020212fc11e80c5017e12f422c85032936022613e95c309020cd4065401f820208f4016808908b645840458503017e007c13e84810195007e04491610116099cafa81010242025400f81d31d3203b401686e92a6e05e47eb817682f31f1c58188ed059e03f20bbc347073d022e044916102021164070847f0906022a070c23d009a1cc4afb408b81120404090809508b612f49d589830216458474c81d3005a0c741348fd70116104c1a3408b885a0e7a044c6e9020202240908095005a0134364815b05b6022c314817704be4eaca9b80e129be05e40fd88ed103d05e6364815b0852097c366808b10360db489181cb073e15bc3ae803d153d03860808121012a022402686c902b605dc12f953727561314366808b10360b6c2738629174605e4124836d2246072c0e282e7073e21cc80085eb01c105e604481690f8e1d820bbc43d02f1022611e8088824308f437184bf0d860134044c4e52686022413f410d8c360a1a04ac095024204340804121820212f4262825f29be398c0b4836d02420bbca8a8175807a0182090c101024205c612f802a808b01140ad416984e2560a090c095021b06fc076845908b6398c3f38a41021750f41434045808a033a080c121020252bc086895b02e2398c04c828d005a042c0df8f6b0016005c8ee823d1d92170415d937902d105c6090843702e2002c7b54171824204344ad810110d6051c0b894af085a07243e381e701f621cc0088841060905c60868121021607cc9bf868f03964f24891815a82430434080810b295e256c09081a51d9258141bd839502cd05ae7eb81cc8243042c090814f08e1048613e810d005a0e7c1d081210b9a05dc0c781cd02922802090c10d12b6040408581bf073e256c0b894af1d920c640ba841d01f6067452182e6821b0404a5781a51d925814086808f11b20e7c18c8175083a0642086c1a503923b2415d810b020205aca57823d011e236415586d1021a1704090857f086e163420a819b0dd20dc40cc41a58216040404781be833752bc37482b526f20f3a0c8c0fb033505d620d831882d752bc445925d242200ac0a7840502ea3e1c09985ad095a12e486641018dc61c1c361810b2a724f3c00580150dc60d0488787112b2252bc080801b01424404a498ec90e121a4435e8b3b010e095c0ad8529178a05ac15d835282d70b140d7839f061a15bc2c6410baa4224a4a57810b0dd247747b58191001606941558f9b034e1d9421b94af0da23e6c11e816f0f460e7c142816a834f09f422f85630ac20cd4a8141a58d9e44f43f38562833716342bf416fa4ba3b24183410ba95e24a4875887302de1b3c95586d102fe042c3178b7c82df3dac005801723ba09f4a578929026e11ac0b48aa104f205ba0c8c6c712ad06161268b7d02ff1b4495584490ef218b20bcd547037d058e1b7864f006e08cc544415f82be572406c8229045642aa0afc15f20fe0364119924082bf057c85c82272141057e11288e082bb134c0cd4009a8b6002489141539ca2) (ReplayFast.packedGroup 6 0x8f4000801d03da000c55f825f004a004c07782b108360ab417a81ff01520f4c1f986eb06e61c140e6402585ea0bb417782a5054e0a7c1f8837706ea1b9c4748adf03762e6a003c0030686000400e84eb216642d455f80072142004c077810720ae147402e85ed2172205c264832f217642c483f87730072064a009ce63234e06ba003c2ed05520a94144800720ae424428e86dd036607f2001c001003a13ac1ca800305da0bbc15482a50026009485a800720ae424428e86dd013e12bc1a488fb04de09dc48d85b5091d0096000801d157e097c15382a5004a3e6c06b95731f3e0b02012c01d00020a940098abf04be0aa4275826f02d209c416b80e10692199419381e10da62df433d852f00fa01443b691a0802742cc9448213044248ec8d992ea800f018c02e90910546415a001c3950006001c027801316fa2a4c4208196800f4ac400e92af000242842758abf04be001c264808b255a1ab43618f9f006214dc0d792b911d602b436c943500b5001e85080572562057c73192b30e9a02b422786148007000480e92fd2876398a000c01d0002001c12a808f01fe072400181c30a3e1074012825f072a0e7c20287d300760bb409692af03624ae201dc00704aa000407f8003038607241da851f29120182012c0f9000d000e11e808f02b2001c12a8287000203fc03381610006023c00380e308b646c40ad81bd039200742678025010e00f439e873905ce161c5e3925f02522be4055851d020a447a012c08f000e0004071845b236209fc2728f4b01f9001e0038025000203fc8f2808f007600f43b484eb0082028426582350ada2f1c02695950132072c3e385eb1ede0a54001842f011200cc57c8227022243e2026cbc701fe00f411e81cd03123a74a7e87670d1e01343e38f6f0b0e02bc57c404d85ce1dfc063815a8083001c012804d23ca02c400080ff011e00f400e925f00810136202959511b501062c680c280771f7400f4025800e023c000801d004a00ec268845723ca02c42b68103047a062406681cb05da04b40ca82b71d2d00ee0128007000202848f2856d046a00ec020806f026208f480e80fd29fa02ec16781a8808300ec0008007011e0094265823500de08f480e80fd05aa010416784ff268602ea020c1cd035208ec794403b8002001c01582ec804b023c3ee823d099e0c2c01284cf0fba001c14382590342553c8d88001003a013414a82e9039601da012c4cf0fba031200fc6fd0dfe0482003c00704be023a003c27d050d000611e808f02b20004047800704aa108400f81c905c6070c9b580e308b6056c01287570e720182012c2ef05ae2a4c14d401f85520002003c205005600048f280b1000e007400f803b11ee019420280870eae0a9c118837b072a009402080a723f101062d7826b0a3a462a012d46325d9007e000808f003e132c0ad827f0c360734aaa8001160a023c26580350142001c170823f0e621d1413a80251b5256c40878848803f000400f87dd00820c542cc829880cb111c17740418fba000416f810d008101360668287052a2c9a00fc02b003a000400391e50162023c2688a3711ee1164202801f160a1f9c08540078002001c143825900d60004003808f050e10dc12a81cd00f20bba003c001086e001a020c27f03960a5201ac62906be0b6a003c001053a001c1d0839f05ea106c047825f099600d4177875706e21f3c472815a806b4d5c3988d26800f001c1cf86990d1e02ec000829d07420bd420d808f099600ec13f8627031a22b2003c39f07420bd407186e704010006003800100820074049808f11ee021449e84cb08b2019c2c5832700be101401a804d0329017e11e8158806b101401a804d8642543a01ac0f707bd001e20a80010082007404788f7010a24f42658459055e019c19382470bae00aa000c08f003a024c268825f0056023c00e809309a2097c275800702b600ec5f6954705c623dc0898429055e000408e82c9153d00061cf8395006a4acc95692af22de4ac4227851d000100d6009942f0f41001e047801d01260a24034809101ca2fb40328007009a058408d83d1073e0d0c02f832d055e13ac027803500e61aec4758763016e08543f69286816f02dc963405f812601a4072806502c20f445f6827f0c4e001c048804d0236017c38c881e81cb0074049808f09a201a4048825f09d6044c072839f08360bd415a823f26fa10bc00180ed010a551c07a86c50b160c9c027807315f217bc35d810511d6447c345912481db023c049806901ca0e7c0898091047a10a42b786e711d20dc454f40e580d2024c1e8937d0d921cf419381a081230e840c3406980be023c00e809309a2028411e80692a8e09fc30d80ef01ca0e843db80ed01220ee43f983570e6a1d0c39f804f256e077c5e24091847a023c00e809309a201a407683a104be551c13f86270c361ad40e681c326d60dcc048836881db0ed421086b503990396034954b02c2039419e83370d8a1fcc1a5913081cb23dc0a4839f08360d8c39740b782964a0a039c0730aa5024e3ee808b011e1af456284cf050d022e2c58327012501de0968194809b001c9a7401f816e007c115821f243a039490c401f803e075410892a30b564a6a00fd26b24b216ac8f0401d8202022c22c8077003a013400f86e901c224a425e810901da24a40bc4109850e))) (q (ReplayFast.packedGroup 6 0xf48db808f0f7200740a785c50b360e7c00d81150381007612a814480330724008c019039a008c74e8061003225249f8880904b200f4129814f0b3600742e08f6b01ce00649f8803d04b2094c0a7859b0ea60e541cf808f003e00440b3401f807a00649f8825904a6053c2cd801d02de3dac00582c107820ed43a98809129217040508181227a0d549b486b0803b0e541cf803d011e006c0e087530355006604c801904b200f406882bb004608f4143816f0142053c2a8862f012d006600c802b0c7a03ec043802300be023c29480330102417200cc63d057202d2004c51d0012124434281e48023000434987068013017428e809e800f004400380090b361f943fc806f0046017c384801913e62a7c1d482e51526014c34482eb25b10066011801385761f0400040118012001c2cd8395042e1d5c01e82bb013203440e485510c5e008c11e816f012d002606a8011105a002400980232b2a0e3464f401387020264209844508720fbc1c98c8a801320b40088059001232c2008c12500dd001e003806f024a00ac009800700220e2c4278c9c8023004c4f9801100fe108c49a81e9000e1c3c6558ca918ce323c0b98a148027004c015841f00220b4c0e64013800e004c0f4802e8027062c0158259050a1f2420f8809000e1fec3fc8011049e0b4c20280130722008c027806f01e2306411c82bf0f4632a40ee827b0e260bac7ac85850e124b3a009c02b000e32244278c7c802300bc003c0070056002601195150f6d001e015802300c200f40a782bc800b1bf410787b68007204c0374001803a00040018005157e0004001801d06221c24002c0050006000400e80070622057415e813900c1001e00180f9047a0564001801d057a00140038395073e0462003c0030002007418886fd02ba1b0401381ed000a001ca8a8e7d050e0734a9683f30c32144a003c003050e000400e800302ba116c26b80050f6e0e8415e83110dfa1f3c360858b06e208f421981cd03ee18648ad82e7035d0016015827d050e000e000801d00120084002825f005600140048001000e0064009801f000602fc0b59160800700040048019000a004c0018459000e004476f89fd0e2a0e7c1d082f7027d007e002801900060e7c1d080010012004c008845906d6444419580bf060204fa00cc007000a11640048001003a021c00c801f04121b4428e857f0b1603ea00fc007000a1164004858b0282086c3c2844705cd00660029161050205d2003c005000e00f400c91610502018200cc009000a001c00c803d04aa062c22c825f0142007c15286db04360de400b817c803f00240008f9b031a0e8200cc45900020abc3e387850b0e050406f400784aa00140008009003a280c0018013073e0e8420e8007038600648b0871d0e01006607780be802300b40b1400784aa02840008c0306c605b409b818e800b000400480a1227a001c002815f004a023400e801902c6004400f81c9035a00c414186550a16027454d8b74806300c40374005839e0012018c153010221045bf4025801200740008019000e028489e815f02c6004400f8397206e080c0a381f90bb2026c0408152803f012c0a780a100360e8418f827d0bb618941ac859b10920e8c1fa8a931eca11ac09f87270e5a00341008248800f0064050913d0012000411e801f1f360aac21b839f000e0e8200fc14f003e01bc01282a50145009641a80b4803f0a94176401b872a0e7c041401980320264050913d029e007c375801a803f021c0a7800900023e6c368839f074214a42cd95150ab9006e15286db01461d9c005869108d5006600480a1227a000400e80110dd6121a008c1f100350026012801f026a205c000801d004a00dc00f80990516028414981172b2a072c0e48087006200640ad82db006a204400484e7085a03a400888a3224603240218039072e39bc11b4039978a037418d4037804a007c0a780a1052600c4000801d0f02048c36f8a0500321c1c0d58691051600d41cf83a10b361d9c775813a806b070401d81a3044600142499082804b035c3848665006a000c1cf802506ca0a1201ac1710e1100c601886650e120cbc12f802b004900c63618f61003f132400f4025803a00040108031004a0302018c629102e0b6a012c0130002000c1d0839f083604dc17a9357003a0084012815b1f7a006c144815d068613ac027803700f61aec4758763038e01bc109876f25090096000801d102e0082009c003073e0e8417a8001047a0bb4177841b054a252445680070c4e09fc13b82da800f0bb420d82f5115a187404a866504a5000e0008003000e0bb417782a500261164ab9828d1f36025445381d28027000c00382ed05de0a940378001003a07b40ae8021006a05a42ee825f13322a3c20288a7023e1edc05e85e10a7a336c6698c1f0372320a003c00700060094000801d09d6004c37581ff015200c400980ef157e205c19784c9088600e401dc225045e001403692388073036482a822925624abc956820b09f500c6010887502bd0096000801d03da2afc009901d056e097c4b083792876086c00b802112b205f2003c003000200740f6823d000e1edc0378abf04be0094018901d2876054a018c0070f6e08f4000801d03da000c55f825f004a004c07782b108360ab417a81ff01520f4c1fa8031050a2122018c0070f6e) (q (ReplayFast.packedGroup 5 0x34008802301e6105c004800b0002004c9668003001e2a4c38d40038046005400385fb0552000a00ac00d0029004e00680230022012454980ea8017002c00680a480030034000400b801600360088023005620d400980d48017004478f871b00462a4c1fd8835109e002c06a8c4f058e055a005c011001a002c0e5884f194d002e005884f106a210468c8d3303960344698400d8022034c79180d1001a0352001c329236d00060008002802b000454f4011800201ba007c00105d500160028252800f0004002826504f2201c0c583af0e121604230800703ea1e8a006c835010e3362005c0871a5d00260008708800f16442fd400584fa00ac002825504b2008c02a81cc800b09640014001800a008caca80070eae02d415c8005004600ac02f80870a52002400280230056017c0004009800a008c015805f01010006047802300021434349869b0e0e436a002c011000e001400583a0800b001c3ab806100120012005c755041d0026a8a8022800b0024005800d04aa0b0c00c81550f6e001400387570046035400a836d001e46ac834822d2389003e41c8aa48013002c006825505860064004800f1549005617087c6801f001c3ab80588013002c00682550012008c14384cb007e0b0c00c81550f6e001c3ab91bd00c20b8439c829502b50026005800d04aa0b0c00c81550f6e00143b4800901720a0416691c3238a0a5426590fd0a1246fa002c00b00320014261800e800b00640e6800504aa002c37f80070eae0acc3be858b002e00541668060802b001c21082550316002c2648011048a1e8c3c586a3002a27e200bc00b000e1bf43ab83a1041e018200ac07502b500163c080048013060c0054005802a002c264948b0142006401184eb00220a0400287392a2a01140ad81430742033c083802901720bf48e0913f001246fa00ac019001f032c011400b8032001c047800b039a10840078015026a057200ad10f279e01c40f5400f80320734047800b04aa0a1c06d400b8032073400a825100161e0c00880a10f460b94093400b811e003c00580070eae1d543be94930356206409d828a802b001c210804b03d60acc005800f011e00848b0801b0096053c05080070eae10ec3e687c5061e0f0c059400f829e001c2e3800d084243ac0f5400d80320732005c019000e007400c81cd002e003c006800b000e0b84050801527be067c0239508802b001c1708281011e1d5c00a4017800e0b8414080a1011e1d5c1aa8015851600fc2ae400b829e09f400c8007002a005c00581cd08f6076a00ec13d039900660118e9d0023001c3ab8060800f008c00393550001001e00380110032) (ReplayFast.packedGroup 1 0x8c005800d0006001412f840504ca00440008007002a07a44278c1919520a4463e4007838a002a001c0030046001611e80048007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39395 : (runProg 6 (evenMask 217) (s39395,get4 s39395 0) p39395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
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
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h103 h104 h119 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3115 29) 45),Z6574,(R u1 Z3 1)⟩,⟨Z980,(R (R Z4115 u12 12) u76 76),Z7350,Z980⟩,⟨(R u29 Z1555 29),(R Z4885 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2297 45),(R Z5617 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u20 Z160 20),Z3395,Z6796,(R u20 Z160 20)⟩,⟨Z1144,Z4354,Z7571,Z1144⟩,⟨Z1800,(R (R Z4982 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u80 Z2474 80),(R Z5833 u103 103),(R u80 Z2474 80),(R u80 Z2474 80)⟩⟩,⟨⟨Z354,Z3651,Z6946,Z354⟩,⟨Z1304,Z4587,Z7734,Z1304⟩,⟨Z1956,Z5068,Z1956,Z1956⟩,⟨(R Z2675 u124 124),Z6116,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z3990 u72 72),(R Z7120 u104 104),(R Z562 u76 76)⟩,⟨Z1413,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1413,Z1413⟩,⟨Z2161,Z5308,Z2161,Z2161⟩,⟨(R u119 Z2873 119),Z6405,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3209,(R Z6622 u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z999 20),Z4156,Z7496,(R u20 Z999 20)⟩,⟨(R u93 Z1593 93),(R (R Z4914 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2322 109),Z5713,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3465,Z6818,(R u65 Z239 65)⟩,⟨Z1179,Z4404,(R Z7607 u104 104),Z1179⟩,⟨Z1826,(R (R Z5001 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2515 113),Z5960,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3710,(R Z6974 u104 104),(R u1 Z414 1)⟩,⟨Z1337,(R Z4623 u103 103),(R Z7774 u104 104),Z1337⟩,⟨(R Z1998 u55 55),Z5147,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2754,Z6182,Z2754,Z2754⟩⟩,⟨⟨(R u80 Z708 80),(R Z4027 u72 72),Z7161,(R u80 Z708 80)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R Z4802 u72 72),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨Z2184,Z5464,Z2184,Z2184⟩,⟨Z2978,Z6440,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u60 Z3275 60) 64),Z6717,(R u65 Z65 65)⟩,⟨(R u93 Z1076 93),Z4196,Z7516,(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z4932 u12 12) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2339 45),Z5745,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z290,Z3542,Z6839,Z290⟩,⟨(R u20 Z1206 20),Z4499,Z7646,(R u20 Z1206 20)⟩,⟨Z1848,(R (R Z5019 u12 12) u76 76),Z1848,Z1848⟩,⟨(R u113 Z2551 113),Z6002,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3759,Z7054,(R Z481 u12 12)⟩,⟨Z1359,Z4679,Z7846,Z1359⟩,⟨Z2042,Z5213,Z2042,Z2042⟩,⟨Z2778,Z6250,Z2778,Z2778⟩⟩,⟨⟨(R u80 Z759 80),(R (R Z4062 u12 12) u76 76),Z7239,(R u80 Z759 80)⟩,⟨(R u93 Z1490 93),(R Z4829 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2220,Z5508,Z2220,Z2220⟩,⟨Z3037,Z6474,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3333,Z6742,(R u1 Z103 1)⟩,⟨Z1122,Z4251,(R Z7539 u104 104),Z1122⟩,⟨Z1756,(R (R Z4965 u12 12) u76 76),Z1756,Z1756⟩,⟨(R u45 Z2394 45),(R Z5790 u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z314,Z3616,Z6863,Z314⟩,⟨Z1231,Z4546,(R Z7689 u104 104),Z1231⟩,⟨(R u45 Z1885 45),(R (R Z5037 u12 12) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z528,Z3875,Z7090,Z528⟩,⟨Z1393,Z4731,Z1393,Z1393⟩,⟨(R u109 Z2110 109),(R Z5260 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u119 (R Z2836 u103 103) 119),Z6367,(R u119 (R Z2836 u103 103) 119),(R u119 (R Z2836 u103 103) 119)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4087 u12 12) u76 76),Z7314,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1507 29),(R Z4857 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u60 Z2245 60),Z5554,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z6524,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 (R u93 Z3147 93) 109),Z6582,(R u1 Z18 1)⟩,⟨(R Z985 u84 84),(R (R Z4120 u12 12) u76 76),(R Z7370 u104 104),(R Z985 u84 84)⟩,⟨(R u29 Z1565 29),(R Z4899 u72 72),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2302 45),Z5643,(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3422,Z6800,(R (R Z190 u72 72) u84 84)⟩,⟨Z1148,Z4366,Z7579,Z1148⟩,⟨(R Z1813 u103 103),(R (R Z4987 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2494 49),Z5845,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z360,Z3674,Z6950,Z360⟩,⟨Z1315,(R Z4592 u103 103),(R Z7741 u104 104),Z1315⟩,⟨Z1968,Z5093,Z1968,Z1968⟩,⟨(R (R Z2679 u84 84) u124 124),Z6126,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3996 u72 72),Z7125,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u20 Z1418 20),(R Z4759 u72 72),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2170,Z5421,Z2170,Z2170⟩,⟨(R u113 Z2921 113),Z6412,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z35,(R u119 Z3255 119),Z6634,Z35⟩,⟨(R u20 Z1003 20),Z4167,Z7502,(R u20 Z1003 20)⟩,⟨(R u64 Z1624 64),(R (R Z4919 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2326 109),Z5720,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z255,Z3503,Z6822,Z255⟩,⟨(R u119 Z1184 119),Z4415,Z7621,(R u119 Z1184 119)⟩,⟨Z1830,(R (R Z5005 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2519 113),Z5976,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3718,Z6982,(R u65 Z440 65)⟩,⟨Z1344,(R Z4643 u103 103),Z7784,Z1344⟩,⟨(R Z2002 u55 55),Z5163,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2763,Z6190,Z2763,Z2763⟩⟩,⟨⟨(R u80 Z712 80),(R Z4035 u72 72),Z7203,(R u80 Z712 80)⟩,⟨(R u29 Z1472 29),(R Z4806 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2197,Z5476,Z2197,Z2197⟩,⟨Z2990,Z6452,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u64 Z3279 64),(R Z6723 u104 104),(R u65 Z69 65)⟩,⟨Z1091,Z4215,(R Z7523 u104 104),Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4952 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2359 109),Z5752,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R Z294 u72 72),Z3566,Z6843,(R Z294 u72 72)⟩,⟨Z1210,Z4518,Z7658,Z1210⟩,⟨Z1858,(R (R Z5023 u12 12) u76 76),Z1858,Z1858⟩,⟨(R u113 Z2555 113),Z6010,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z502,Z3773,Z7059,Z502⟩,⟨Z1370,Z4695,Z1370,Z1370⟩,⟨Z2046,Z5224,Z2046,Z2046⟩,⟨Z2782,Z6272,Z2782,Z2782⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z4067 u12 12) u76 76),(R Z7257 u104 104),(R u80 Z813 80)⟩,⟨(R u93 Z1494 93),(R Z4838 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2225,Z5526,Z2225,Z2225⟩,⟨Z3043,Z6488,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3351,Z6753,(R u65 Z117 65)⟩,⟨Z1128,Z4326,(R Z7544 u104 104),Z1128⟩,⟨Z1761,(R (R Z4969 u12 12) u76 76),Z1761,Z1761⟩,⟨(R u45 Z2398 45),(R Z5795 u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z321,Z3620,Z6872,Z321⟩,⟨(R (R Z1250 u72 72) u84 84),Z4551,Z7698,(R (R Z1250 u72 72) u84 84)⟩,⟨(R Z1920 u103 103),(R (R Z5042 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6060,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨(R Z536 u12 12),Z3880,Z7096,(R Z536 u12 12)⟩,⟨Z1400,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1400,Z1400⟩,⟨(R u109 Z2122 109),Z5275,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2840,(R Z6371 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z926,(R (R Z4095 u12 12) u76 76),Z7321,Z926⟩,⟨(R u93 Z1527 93),(R (R Z4868 u72 72) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2254 60),(R Z5565 u103 103),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z3061 60),(R Z6538 u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3169 64),(R Z6602 u104 104),(R u65 Z22 65)⟩,⟨(R u20 Z991 20),Z4132,Z7390,(R u20 Z991 20)⟩,⟨(R u29 Z1569 29),(R (R Z4906 u12 12) u76 76),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2314 109),Z5657,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z194,Z3454,Z6807,Z194⟩,⟨Z1169,Z4384,Z7583,Z1169⟩,⟨Z1818,(R (R Z4992 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2507 113),Z5859,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z369,Z3680,Z6954,Z369⟩,⟨Z1323,Z4606,Z7748,Z1323⟩,⟨(R Z1972 u104 104),Z5110,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2714 113),Z6146,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z671,(R Z4008 u72 72),(R Z7137 u104 104),Z671⟩,⟨(R u60 Z1426 60),(R Z4773 u72 72),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2176,Z5430,Z2176,Z2176⟩,⟨(R u113 Z2934 113),(R Z6420 u104 104),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3267 64),Z6662,(R u1 Z39 1)⟩,⟨(R u20 Z1007 20),Z4175,Z7506,(R u20 Z1007 20)⟩,⟨Z1643,(R (R Z4924 u12 12) u76 76),Z1643,Z1643⟩,⟨(R u45 Z2331 45),(R Z5727 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z263,Z3521,Z6829,Z263⟩,⟨(R u119 Z1192 119),Z4435,(R Z7635 u104 104),(R u119 Z1192 119)⟩,⟨Z1834,(R (R Z5010 u12 12) u76 76),Z1834,Z1834⟩,⟨(R u49 Z2524 49),Z5984,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3733,Z6987,(R u65 Z452 65)⟩,⟨Z1348,Z4651,(R Z7798 u104 104),Z1348⟩,⟨Z2034,(R Z5170 u103 103),Z2034,Z2034⟩,⟨Z2770,Z6210,Z2770,Z2770⟩⟩,⟨⟨(R Z745 u16 16),(R Z4046 u72 72),(R Z7207 u104 104),(R Z745 u16 16)⟩,⟨(R u29 Z1477 29),(R Z4816 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2210,(R Z5486 u103 103),Z2210,Z2210⟩,⟨(R Z2994 u124 124),Z6460,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 (R u60 Z3283 60) 64),Z6734,(R u1 Z89 1)⟩,⟨Z1111,(R Z4224 u103 103),Z7528,Z1111⟩,⟨Z1734,(R (R Z4956 u12 12) u76 76),Z1734,Z1734⟩,⟨(R u109 Z2363 109),(R Z5763 u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z298,Z3575,Z6849,Z298⟩,⟨(R u20 Z1214 20),(R Z4524 u103 103),Z7668,(R u20 Z1214 20)⟩,⟨(R Z1865 u104 104),(R (R Z5028 u12 12) u76 76),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2574,Z6022,Z2574,Z2574⟩⟩,⟨⟨(R Z506 u76 76),Z3833,Z7082,(R Z506 u76 76)⟩,⟨Z1382,Z4707,Z1382,Z1382⟩,⟨Z2050,Z5233,Z2050,Z2050⟩,⟨(R u119 Z2817 119),Z6354,(R u119 Z2817 119),(R u119 Z2817 119)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4074 u12 12) u76 76),Z7285,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1498 93),(R Z4845 u72 72),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2236,Z5535,Z2236,Z2236⟩,⟨(R Z3047 u124 124),Z6500,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3359,Z6768,(R u65 Z127 65)⟩,⟨Z1134,Z4336,Z7550,Z1134⟩,⟨Z1770,(R (R Z4973 u12 12) u76 76),Z1770,Z1770⟩,⟨(R u109 Z2420 109),Z5812,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z340,Z3637,Z6889,Z340⟩,⟨Z1254,(R Z4558 u103 103),(R Z7706 u104 104),Z1254⟩,⟨Z1940,(R (R Z5047 u12 12) u76 76),Z1940,Z1940⟩,⟨(R u113 Z2617 113),(R Z6070 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z554,Z3885,(R Z7110 u104 104),Z554⟩,⟨Z1404,(R (R (R Z4741 u12 12) u72 72) u76 76),Z1404,Z1404⟩,⟨Z2145,(R Z5287 u103 103),Z2145,Z2145⟩,⟨(R u64 Z2855 64),Z6378,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4102 u12 12) u76 76),Z7336,(R Z931 u84 84)⟩,⟨(R u93 Z1531 93),(R Z4874 u72 72),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2269,Z5579,Z2269,Z2269⟩,⟨(R u64 (R u60 Z3065 60) 64),Z6548,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3205 u128 128),(R Z6610 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z995 20),Z4148,Z7492,(R u20 Z995 20)⟩,⟨(R u93 Z1583 93),(R (R Z4910 u12 12) u76 76),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2318 109),Z5694,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3460,Z6811,(R u65 Z226 65)⟩,⟨(R Z1174 u55 55),(R Z4392 u103 103),(R Z7597 u104 104),(R Z1174 u55 55)⟩,⟨Z1822,(R (R Z4996 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u113 Z2511 113),Z5871,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3690,Z6960,(R Z378 u16 16)⟩,⟨Z1331,Z4616,(R Z7769 u104 104),Z1331⟩,⟨(R Z1976 u104 104),(R Z5140 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2736,Z6160,Z2736,Z2736⟩⟩,⟨⟨(R Z693 u16 16),(R Z4016 u72 72),(R Z7146 u104 104),(R Z693 u16 16)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4783 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2180,Z5449,Z2180,Z2180⟩,⟨(R u60 Z2958 60),Z6428,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 (R u60 Z3271 60) 64),Z6680,(R u1 Z45 1)⟩,⟨Z1042,Z4186,Z7512,Z1042⟩,⟨(R Z1654 u128 128),(R (R Z4928 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u45 Z2335 45),Z5736,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z270,Z3533,Z6833,Z270⟩,⟨(R u20 Z1202 20),Z4455,Z7641,(R u20 Z1202 20)⟩,⟨Z1838,(R (R Z5014 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u49 Z2530 49),Z5994,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z466,Z3739,(R Z7011 u104 104),Z466⟩,⟨Z1355,Z4667,(R Z7810 u104 104),Z1355⟩,⟨Z2038,Z5183,Z2038,Z2038⟩,⟨Z2774,Z6238,Z2774,Z2774⟩⟩,⟨⟨Z750,(R (R Z4051 u12 12) u76 76),Z7215,Z750⟩,⟨(R u93 Z1486 93),(R Z4822 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2214,Z5501,Z2214,Z2214⟩,⟨Z2999,Z6467,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3320,Z6738,(R u1 Z99 1)⟩,⟨Z1118,Z4239,Z7533,Z1118⟩,⟨Z1750,(R (R Z4960 u12 12) u76 76),Z1750,Z1750⟩,⟨(R u45 Z2384 45),Z5772,(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z303,Z3595,(R Z6856 u104 104),Z303⟩,⟨(R u20 Z1218 20),Z4535,Z7676,(R u20 Z1218 20)⟩,⟨(R Z1869 u104 104),(R (R (R Z5032 u12 12) u76 76) u103 103),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2589 49),Z6036,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z510,Z3866,Z7086,Z510⟩,⟨Z1388,Z4716,Z1388,Z1388⟩,⟨Z2055,Z5242,Z2055,Z2055⟩,⟨(R u119 Z2828 119),Z6362,(R u119 Z2828 119),(R u119 Z2828 119)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4079 u12 12) u76 76),Z7310,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1502 29),(R (R Z4851 u72 72) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2240,Z5540,Z2240,Z2240⟩,⟨Z3051,Z6510,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z139,Z3384,Z6774,Z139⟩,⟨Z1138,Z4349,Z7559,Z1138⟩,⟨Z1787,(R (R Z4978 u12 12) u76 76),Z1787,Z1787⟩,⟨(R u64 Z2449 64),(R Z5827 u103 103),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3644,Z6895,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1287 93),Z4567,Z7716,(R u93 Z1287 93)⟩,⟨Z1947,(R (R Z5053 u12 12) u76 76),Z1947,Z1947⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6082,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨Z558,(R Z3979 u72 72),Z7115,Z558⟩,⟨Z1409,(R (R (R Z4745 u12 12) u72 72) u76 76),Z1409,Z1409⟩,⟨Z2156,Z5296,Z2156,Z2156⟩,⟨Z2859,Z6392,Z2859,Z2859⟩⟩,⟨⟨Z936,(R (R Z4106 u12 12) u76 76),(R Z7345 u104 104),Z936⟩,⟨(R u93 Z1535 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2291 u76 76) u124 124),Z5601,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3070 60) 64),Z6563,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u45 (R u29 Z3121 29) 45),Z6578,(R u1 Z4 1)⟩,⟨Z982,(R (R Z4116 u12 12) u76 76),Z7351,Z982⟩,⟨(R u29 Z1556 29),(R Z4887 u72 72),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2298 45),(R Z5627 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨(R Z163 u12 12),Z3399,Z6797,(R Z163 u12 12)⟩,⟨Z1145,Z4356,Z7572,Z1145⟩,⟨Z1801,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1801,Z1801⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z5837 u103 103),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨Z356,Z3656,Z6947,Z356⟩,⟨Z1307,Z4588,Z7735,Z1307⟩,⟨Z1957,Z5071,Z1957,Z1957⟩,⟨(R (R Z2676 u84 84) u124 124),Z6118,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z563 u76 76),(R Z3992 u72 72),Z7121,(R Z563 u76 76)⟩,⟨Z1414,(R Z4753 u72 72),Z1414,Z1414⟩,⟨Z2164,Z5309,Z2164,Z2164⟩,⟨Z2879,Z6406,Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3211,(R Z6624 u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z1000 20),(R Z4158 u103 103),Z7498,(R u20 Z1000 20)⟩,⟨(R u93 Z1594 93),(R (R Z4915 u12 12) u76 76),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2323 109),(R Z5717 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z244,Z3467,Z6819,Z244⟩,⟨Z1180,Z4406,Z7612,Z1180⟩,⟨Z1827,(R (R Z5002 u12 12) u76 76),Z1827,Z1827⟩,⟨(R u113 Z2516 113),Z5962,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z415 1),Z3712,Z6975,(R u1 Z415 1)⟩,⟨Z1341,(R Z4627 u103 103),Z7776,Z1341⟩,⟨Z1999,Z5148,Z1999,Z1999⟩,⟨Z2758,Z6184,Z2758,Z2758⟩⟩,⟨⟨(R u80 Z709 80),(R Z4028 u72 72),Z7165,(R u80 Z709 80)⟩,⟨(R u29 Z1468 29),(R Z4803 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2185,Z5469,Z2185,Z2185⟩,⟨Z2979,Z6444,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u60 Z3276 60) 64),Z6718,(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4198,Z7517,(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4933 u12 12) u76 76),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2356 109),Z5746,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z291,Z3543,(R Z6840 u104 104),Z291⟩,⟨(R u20 Z1207 20),Z4506,(R Z7652 u104 104),(R u20 Z1207 20)⟩,⟨Z1852,(R (R Z5020 u12 12) u76 76),Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z6004,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3761,Z7055,(R Z483 u12 12)⟩,⟨Z1360,Z4680,Z1360,Z1360⟩,⟨Z2043,Z5217,Z2043,Z2043⟩,⟨Z2779,Z6254,Z2779,Z2779⟩⟩,⟨⟨Z776,(R (R Z4063 u12 12) u76 76),(R Z7240 u104 104),Z776⟩,⟨(R u93 Z1491 93),(R (R Z4830 u72 72) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2222,Z5511,Z2222,Z2222⟩,⟨Z3038,Z6476,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3335,Z6743,(R u1 Z104 1)⟩,⟨Z1124,Z4314,(R Z7540 u104 104),Z1124⟩,⟨Z1758,(R (R Z4966 u12 12) u76 76),Z1758,Z1758⟩,⟨(R u45 Z2395 45),(R Z5791 u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z315,Z3617,Z6864,Z315⟩,⟨Z1236,Z4547,Z7691,Z1236⟩,⟨(R u45 Z1886 45),(R (R Z5038 u12 12) u76 76),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u113 Z2604 113),Z6054,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z531,Z3877,Z7092,Z531⟩,⟨Z1394,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1394,Z1394⟩,⟨(R u109 Z2115 109),Z5262,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u119 (R Z2837 u103 103) 119),Z6368,(R u119 (R Z2837 u103 103) 119),(R u119 (R Z2837 u103 103) 119)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4091 u12 12) u76 76) u103 103),Z7315,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),(R Z4858 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2247,(R Z5561 u103 103),Z2247,Z2247⟩,⟨(R u64 (R u60 Z3058 60) 64),Z6528,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 (R u93 Z3150 93) 109),Z6584,(R u65 Z19 65)⟩,⟨(R Z986 u84 84),Z4122,(R Z7375 u104 104),(R Z986 u84 84)⟩,⟨(R u29 Z1566 29),(R Z4900 u72 72),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2303 45),Z5645,(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3427,Z6801,(R (R Z191 u76 76) u84 84)⟩,⟨Z1154,Z4367,(R Z7580 u104 104),Z1154⟩,⟨(R Z1814 u103 103),(R (R Z4989 u12 12) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2498 49),Z5848,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z363,Z3675,(R Z6951 u104 104),Z363⟩,⟨Z1316,Z4595,(R Z7742 u104 104),Z1316⟩,⟨Z1969,(R Z5094 u103 103),Z1969,Z1969⟩,⟨(R (R Z2680 u84 84) u124 124),Z6130,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4003 u72 72),Z7126,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u60 Z1420 60),(R (R Z4760 u72 72) u103 103),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2171,(R Z5423 u103 103),Z2171,Z2171⟩,⟨(R u113 Z2927 113),Z6414,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3260 u128 128),Z6647,(R u1 Z36 1)⟩,⟨(R u20 Z1004 20),Z4171,Z7503,(R u20 Z1004 20)⟩,⟨(R Z1627 u16 16),(R (R Z4920 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2328 109),Z5723,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z256,Z3505,Z6823,Z256⟩,⟨Z1186,Z4416,Z7625,Z1186⟩,⟨Z1831,(R (R Z5006 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2521 113),Z5978,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3719,(R Z6984 u104 104),(R u65 Z441 65)⟩,⟨Z1345,(R Z4644 u103 103),Z7785,Z1345⟩,⟨Z2031,Z5164,Z2031,Z2031⟩,⟨Z2764,Z6192,Z2764,Z2764⟩⟩,⟨⟨Z714,(R Z4036 u72 72),Z7204,Z714⟩,⟨(R u29 Z1473 29),(R Z4809 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2198,Z5477,Z2198,Z2198⟩,⟨Z2991,Z6454,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u64 Z3280 64),Z6724,(R u65 Z70 65)⟩,⟨Z1095,Z4219,Z7524,Z1095⟩,⟨Z1712,(R (R Z4953 u12 12) u76 76),Z1712,Z1712⟩,⟨(R u109 Z2360 109),(R Z5753 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z295 u72 72),Z3568,Z6845,(R Z295 u72 72)⟩,⟨Z1211,Z4519,(R Z7660 u104 104),Z1211⟩,⟨Z1859,(R (R Z5024 u12 12) u76 76),Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z6012,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z503,Z3813,(R Z7060 u104 104),Z503⟩,⟨Z1374,Z4702,Z1374,Z1374⟩,⟨Z2047,Z5229,Z2047,Z2047⟩,⟨Z2783,Z6274,Z2783,Z2783⟩⟩,⟨⟨(R u80 Z819 80),(R (R Z4068 u12 12) u76 76),Z7259,(R u80 Z819 80)⟩,⟨(R u93 Z1495 93),(R Z4840 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2229,Z5527,Z2229,Z2229⟩,⟨Z3044,Z6494,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3352,Z6755,(R u65 Z118 65)⟩,⟨Z1131,Z4327,Z7546,Z1131⟩,⟨Z1762,(R (R Z4970 u12 12) u76 76),Z1762,Z1762⟩,⟨(R u109 Z2409 109),Z5797,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z322,Z3632,Z6876,Z322⟩,⟨(R Z1251 u72 72),Z4552,Z7699,(R Z1251 u72 72)⟩,⟨Z1924,(R (R Z5043 u12 12) u76 76),Z1924,Z1924⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6062,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨(R Z537 u12 12),Z3881,(R Z7099 u104 104),(R Z537 u12 12)⟩,⟨Z1401,(R (R (R Z4738 u12 12) u72 72) u76 76),Z1401,Z1401⟩,⟨(R u109 Z2128 109),(R Z5277 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2851 64),(R Z6372 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z927,(R (R Z4096 u12 12) u76 76),Z7326,Z927⟩,⟨(R u93 Z1528 93),(R Z4869 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2256 60),Z5567,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z3062 60),(R Z6540 u104 104),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3170 64),(R Z6604 u104 104),(R u65 Z23 65)⟩,⟨(R u20 Z992 20),Z4134,Z7489,(R u20 Z992 20)⟩,⟨(R u93 Z1580 93),(R (R Z4907 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2315 109),Z5658,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3455,Z6808,(R u1 Z195 1)⟩,⟨(R Z1170 u55 55),Z4386,Z7585,(R Z1170 u55 55)⟩,⟨Z1819,(R (R Z4993 u12 12) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2508 113),Z5864,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z372,Z3684,Z6956,Z372⟩,⟨Z1327,Z4607,Z7749,Z1327⟩,⟨(R Z1973 u104 104),Z5122,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z6148,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩⟩,⟨⟨Z688,(R Z4011 u72 72),Z7138,Z688⟩,⟨(R u60 (R u20 Z1428 20) 60),(R Z4778 u72 72),(R u60 (R u20 Z1428 20) 60),(R u60 (R u20 Z1428 20) 60)⟩,⟨Z2177,Z5434,Z2177,Z2177⟩,⟨(R u113 Z2939 113),Z6422,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3268 64),Z6664,(R u1 Z40 1)⟩,⟨(R u20 Z1008 20),Z4176,Z7507,(R u20 Z1008 20)⟩,⟨(R u80 Z1644 80),(R (R Z4925 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2332 45),(R Z5730 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z267,Z3527,Z6830,Z267⟩,⟨(R u119 Z1193 119),(R Z4439 u103 103),Z7637,(R u119 Z1193 119)⟩,⟨Z1835,(R (R Z5011 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u49 Z2525 49),Z5986,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z455,Z3735,Z6990,Z455⟩,⟨Z1349,Z4652,(R Z7801 u104 104),Z1349⟩,⟨Z2035,(R Z5171 u103 103),Z2035,Z2035⟩,⟨Z2771,Z6212,Z2771,Z2771⟩⟩,⟨⟨(R Z746 u16 16),(R Z4047 u72 72),Z7208,(R Z746 u16 16)⟩,⟨(R u29 Z1483 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2211,Z5495,Z2211,Z2211⟩,⟨(R Z2995 u124 124),(R Z6462 u104 104),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u64 Z3284 64),Z6735,(R u1 Z90 1)⟩,⟨Z1114,Z4227,Z7529,Z1114⟩,⟨Z1735,(R (R Z4957 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u109 Z2364 109),(R Z5766 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z299 u72 72),Z3589,Z6850,(R Z299 u72 72)⟩,⟨Z1215,Z4527,Z7670,Z1215⟩,⟨(R Z1866 u104 104),(R (R (R Z5029 u12 12) u76 76) u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2575,Z6024,Z2575,Z2575⟩⟩,⟨⟨(R Z507 u76 76),Z3854,Z7083,(R Z507 u76 76)⟩,⟨Z1383,Z4708,Z1383,Z1383⟩,⟨Z2051,Z5234,Z2051,Z2051⟩,⟨(R u119 Z2818 119),Z6356,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4075 u12 12) u76 76),Z7307,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1499 93),(R Z4847 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2237,Z5536,Z2237,Z2237⟩,⟨(R Z3048 u124 124),(R Z6502 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3373,Z6769,(R u65 Z128 65)⟩,⟨Z1135,(R Z4338 u103 103),Z7552,Z1135⟩,⟨Z1782,(R (R Z4974 u12 12) u76 76),Z1782,Z1782⟩,⟨(R u109 Z2421 109),(R Z5817 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z343,Z3639,Z6890,Z343⟩,⟨(R u29 Z1255 29),(R Z4559 u103 103),(R Z7709 u104 104),(R u29 Z1255 29)⟩,⟨Z1943,(R (R Z5049 u12 12) u76 76),Z1943,Z1943⟩,⟨Z2628,(R Z6072 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z555,(R (R (R Z3974 u12 12) u72 72) u76 76),Z7111,Z555⟩,⟨Z1406,(R (R (R Z4742 u12 12) u72 72) u76 76),Z1406,Z1406⟩,⟨Z2150,(R Z5288 u103 103),Z2150,Z2150⟩,⟨Z2856,Z6380,Z2856,Z2856⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4103 u12 12) u76 76),Z7341,(R Z932 u84 84)⟩,⟨(R u93 Z1532 93),(R Z4875 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2270,Z5580,Z2270,Z2270⟩,⟨(R u60 Z3066 60),Z6550,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3206 u128 128),(R Z6612 u104 104),(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z4151,(R Z7493 u104 104),(R u20 Z996 20)⟩,⟨(R u93 Z1590 93),(R (R Z4911 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2319 109),Z5698,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3462,Z6812,(R u65 Z227 65)⟩,⟨Z1175,Z4395,Z7599,Z1175⟩,⟨Z1823,(R (R Z4997 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u113 Z2512 113),Z5954,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3691,(R Z6963 u104 104),(R Z379 u16 16)⟩,⟨Z1333,Z4618,(R Z7770 u104 104),Z1333⟩,⟨Z1981,Z5142,Z1981,Z1981⟩,⟨Z2748,Z6170,Z2748,Z2748⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4018 u72 72) u103 103),(R Z7147 u104 104),(R Z694 u16 16)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z4799 u72 72),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2181,Z5458,Z2181,Z2181⟩,⟨(R u60 Z2959 60),Z6430,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3272 64),Z6682,(R u65 Z62 65)⟩,⟨(R u29 Z1044 29),Z4187,Z7513,(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2336 45),Z5737,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z281,Z3536,Z6834,Z281⟩,⟨Z1203,Z4466,Z7643,Z1203⟩,⟨Z1839,(R (R Z5015 u12 12) u76 76),Z1839,Z1839⟩,⟨(R u49 Z2532 49),Z5996,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z477,Z3741,Z7029,Z477⟩,⟨Z1356,Z4668,Z7821,Z1356⟩,⟨Z2039,Z5185,Z2039,Z2039⟩,⟨Z2775,Z6240,Z2775,Z2775⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4054 u12 12) u76 76),Z7216,(R u80 Z755 80)⟩,⟨(R u93 Z1487 93),(R Z4824 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2217,Z5502,Z2217,Z2217⟩,⟨(R u60 Z3005 60),Z6468,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3321,Z6739,(R u1 Z100 1)⟩,⟨Z1119,Z4240,Z7534,Z1119⟩,⟨Z1751,(R (R Z4961 u12 12) u76 76),Z1751,Z1751⟩,⟨(R u45 Z2385 45),Z5777,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z308,Z3613,(R Z6857 u104 104),Z308⟩,⟨(R u20 Z1220 20),Z4538,Z7679,(R u20 Z1220 20)⟩,⟨(R Z1870 u104 104),(R (R (R Z5034 u12 12) u76 76) u103 103),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u49 Z2590 49),Z6046,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z511 u76 76),Z3868,(R Z7087 u104 104),(R Z511 u76 76)⟩,⟨Z1390,Z4718,Z1390,Z1390⟩,⟨Z2056,Z5245,Z2056,Z2056⟩,⟨(R u119 Z2831 119),Z6364,(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4080 u12 12) u76 76),Z7311,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1503 29),(R Z4852 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2241,Z5544,Z2241,Z2241⟩,⟨(R u64 (R u60 Z3053 60) 64),Z6512,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩⟩,⟨⟨⟨Z141,Z3385,Z6793,Z141⟩,⟨Z1140,Z4350,Z7567,Z1140⟩,⟨Z1788,(R (R Z4979 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u64 Z2452 64),(R Z5828 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3645,Z6903,(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1292 93),Z4576,Z7718,(R u93 Z1292 93)⟩,⟨Z1948,(R (R Z5056 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6084,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨(R Z559 u76 76),(R Z3980 u72 72),Z7116,(R Z559 u76 76)⟩,⟨Z1410,(R (R (R Z4746 u12 12) u72 72) u76 76),Z1410,Z1410⟩,⟨Z2157,Z5299,Z2157,Z2157⟩,⟨(R u64 Z2860 64),Z6396,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u20 Z941 20),(R (R Z4107 u12 12) u76 76),Z7346,(R u20 Z941 20)⟩,⟨(R u93 Z1536 93),(R (R Z4881 u72 72) u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5603,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3071 60) 64),Z6564,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u45 (R u29 Z3124 29) 45),Z6579,(R u1 Z5 1)⟩,⟨(R Z983 u84 84),(R (R Z4118 u12 12) u76 76),(R Z7362 u104 104),(R Z983 u84 84)⟩,⟨(R u29 Z1557 29),(R Z4890 u72 72),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2299 45),Z5633,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3413,(R Z6798 u104 104),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1146,Z4362,Z7573,Z1146⟩,⟨Z1811,(R (R Z4985 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u49 Z2490 49),Z5839,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z357,Z3671,Z6948,Z357⟩,⟨Z1309,(R Z4590 u103 103),Z7736,Z1309⟩,⟨Z1960,Z5072,Z1960,Z1960⟩,⟨(R Z2677 u84 84),Z6120,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z3994 u72 72),Z7122,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u20 Z1415 20),(R Z4757 u72 72),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2165,Z5312,Z2165,Z2165⟩,⟨(R (R Z2892 u104 104) u128 128),Z6408,(R (R Z2892 u104 104) u128 128),(R (R Z2892 u104 104) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3237 u55 55),Z6630,(R u65 Z32 65)⟩,⟨(R u20 Z1001 20),(R Z4159 u103 103),Z7499,(R u20 Z1001 20)⟩,⟨(R u93 Z1595 93),(R (R Z4916 u12 12) u76 76),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2324 109),Z5718,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z247,Z3498,Z6820,Z247⟩,⟨(R u119 Z1181 119),Z4407,Z7618,(R u119 Z1181 119)⟩,⟨Z1828,(R (R Z5003 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z5966,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3715,Z6976,(R u1 Z420 1)⟩,⟨Z1342,(R Z4635 u103 103),Z7780,Z1342⟩,⟨(R Z2000 u55 55),Z5159,(R Z2000 u55 55),(R Z2000 u55 55)⟩,⟨Z2760,Z6186,Z2760,Z2760⟩⟩,⟨⟨(R u80 Z710 80),(R Z4030 u72 72),Z7174,(R u80 Z710 80)⟩,⟨(R u29 Z1469 29),(R Z4804 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2187,Z5474,Z2187,Z2187⟩,⟨Z2982,Z6449,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 (R u60 Z3277 60) 64),Z6719,(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z4203,Z7519,(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4935 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2357 109),Z5748,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z292,Z3563,Z6841,Z292⟩,⟨(R u20 Z1208 20),Z4507,Z7653,(R u20 Z1208 20)⟩,⟨Z1853,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6006,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z491,Z3763,Z7056,Z491⟩,⟨Z1362,Z4687,Z1362,Z1362⟩,⟨Z2044,Z5220,Z2044,Z2044⟩,⟨Z2780,Z6266,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z806 80),(R (R Z4064 u12 12) u76 76),Z7242,(R u80 Z806 80)⟩,⟨(R u93 Z1492 93),(R Z4831 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2223,Z5516,Z2223,Z2223⟩,⟨Z3041,Z6484,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3337,Z6745,(R u65 Z115 65)⟩,⟨Z1125,Z4316,(R Z7541 u104 104),Z1125⟩,⟨Z1759,(R (R Z4967 u12 12) u76 76),Z1759,Z1759⟩,⟨(R u45 Z2396 45),(R Z5792 u103 103),(R u45 Z2396 45),(R u45 Z2396 45)⟩⟩,⟨⟨Z316,Z3618,Z6869,Z316⟩,⟨Z1242,Z4548,Z7695,Z1242⟩,⟨(R u109 Z1905 109),(R (R Z5040 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6056,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z533 u12 12),Z3878,Z7093,(R Z533 u12 12)⟩,⟨Z1395,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1395,Z1395⟩,⟨(R u109 Z2116 109),Z5264,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u119 (R Z2838 u103 103) 119),(R Z6369 u104 104),(R u119 (R Z2838 u103 103) 119),(R u119 (R Z2838 u103 103) 119)⟩⟩,⟨⟨Z883,(R (R (R Z4092 u12 12) u76 76) u103 103),Z7317,Z883⟩,⟨(R u29 Z1509 29),(R Z4859 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2248 60),(R Z5562 u103 103),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z6534,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 (R u93 Z3151 93) 109),Z6592,(R u65 Z20 65)⟩,⟨Z988,Z4123,Z7377,Z988⟩,⟨(R u29 Z1567 29),(R Z4903 u72 72),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2312 45),Z5646,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3451,Z6803,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1160,Z4375,Z7581,Z1160⟩,⟨Z1815,(R (R Z4990 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2505 49),Z5853,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z365,Z3677,Z6952,Z365⟩,⟨Z1321,Z4599,(R Z7743 u104 104),Z1321⟩,⟨Z1970,Z5096,Z1970,Z1970⟩,⟨(R u119 (R u113 Z2708 113) 119),Z6132,(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4006 u72 72),Z7128,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u60 (R u20 Z1422 20) 60),(R Z4764 u72 72),(R u60 (R u20 Z1422 20) 60),(R u60 (R u20 Z1422 20) 60)⟩,⟨Z2174,Z5425,Z2174,Z2174⟩,⟨(R u113 Z2928 113),Z6416,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 (R u60 Z3265 60) 64),Z6654,(R u1 Z37 1)⟩,⟨(R u20 Z1005 20),Z4172,(R Z7504 u104 104),(R u20 Z1005 20)⟩,⟨(R u80 Z1638 80),(R (R Z4922 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2329,Z5724,Z2329,Z2329⟩⟩,⟨⟨Z261,Z3506,Z6824,Z261⟩,⟨(R u119 Z1187 119),Z4418,Z7633,(R u119 Z1187 119)⟩,⟨Z1832,(R (R Z5007 u12 12) u76 76),Z1832,Z1832⟩,⟨Z2522,Z5980,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z446 65),Z3724,Z6985,(R u65 Z446 65)⟩,⟨Z1346,(R Z4647 u103 103),Z7789,Z1346⟩,⟨Z2032,(R Z5167 u103 103),Z2032,Z2032⟩,⟨Z2768,Z6198,Z2768,Z2768⟩⟩,⟨⟨Z722,(R Z4042 u72 72),Z7205,Z722⟩,⟨(R u29 Z1474 29),(R Z4811 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2199,Z5479,Z2199,Z2199⟩,⟨Z2992,Z6456,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u64 (R u60 Z3281 60) 64),Z6725,(R u65 Z71 65)⟩,⟨Z1107,(R Z4222 u103 103),Z7525,Z1107⟩,⟨Z1723,(R (R Z4954 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2361 109),Z5757,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3570,Z6846,(R Z296 u72 72)⟩,⟨(R u20 Z1212 20),Z4520,(R Z7661 u104 104),(R u20 Z1212 20)⟩,⟨Z1860,(R (R Z5025 u12 12) u76 76),Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z6018,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z504,Z3823,Z7061,Z504⟩,⟨Z1377,Z4703,Z1377,Z1377⟩,⟨Z2048,Z5230,Z2048,Z2048⟩,⟨Z2785,Z6350,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4070 u12 12) u76 76),(R Z7266 u104 104),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1496 93),(R (R Z4841 u72 72) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2230,Z5530,Z2230,Z2230⟩,⟨Z3045,Z6496,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3353,(R Z6756 u104 104),(R u65 Z125 65)⟩,⟨Z1132,Z4330,Z7547,Z1132⟩,⟨Z1763,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1763,Z1763⟩,⟨(R u109 Z2411 109),Z5806,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z323,Z3633,Z6885,Z323⟩,⟨(R (R Z1252 u72 72) u84 84),Z4553,Z7703,(R (R Z1252 u72 72) u84 84)⟩,⟨Z1936,(R (R Z5045 u12 12) u76 76),Z1936,Z1936⟩,⟨(R u113 Z2615 113),Z6064,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z550,Z3882,Z7101,Z550⟩,⟨Z1402,(R (R (R Z4739 u12 12) u72 72) u76 76),Z1402,Z1402⟩,⟨Z2133,Z5283,Z2133,Z2133⟩,⟨Z2852,Z6374,Z2852,Z2852⟩⟩,⟨⟨Z928,(R (R Z4097 u12 12) u76 76),Z7332,Z928⟩,⟨(R u93 Z1529 93),(R Z4870 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2259 60),Z5573,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z6543,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3183,(R Z6606 u104 104),(R u65 Z24 65)⟩,⟨(R u20 Z993 20),Z4143,Z7490,(R u20 Z993 20)⟩,⟨(R u93 Z1581 93),(R (R Z4908 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2316 109),Z5662,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3456,Z6809,(R u1 Z206 1)⟩,⟨(R Z1171 u55 55),Z4388,Z7591,(R Z1171 u55 55)⟩,⟨Z1820,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1820,Z1820⟩,⟨(R u113 Z2509 113),Z5865,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3688,Z6957,(R Z374 u16 16)⟩,⟨Z1329,Z4608,Z7754,Z1329⟩,⟨(R Z1974 u104 104),Z5133,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u119 (R u113 Z2720 113) 119),Z6150,(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩⟩,⟨⟨Z689,(R Z4014 u72 72),Z7143,Z689⟩,⟨(R u60 (R u20 Z1431 20) 60),(R Z4780 u72 72),(R u60 (R u20 Z1431 20) 60),(R u60 (R u20 Z1431 20) 60)⟩,⟨Z2178,Z5438,Z2178,Z2178⟩,⟨Z2942,Z6424,Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R u60 Z3269 60) 64),Z6668,(R u1 Z42 1)⟩,⟨(R u20 Z1009 20),Z4183,Z7509,(R u20 Z1009 20)⟩,⟨(R u80 Z1646 80),(R (R Z4926 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u45 Z2333 45),(R Z5731 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z268,Z3528,(R Z6831 u104 104),Z268⟩,⟨Z1195,Z4444,Z7638,Z1195⟩,⟨Z1836,(R (R Z5012 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u49 Z2527 49),Z5988,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z459,Z3737,(R Z7001 u104 104),Z459⟩,⟨Z1353,Z4655,(R Z7803 u104 104),Z1353⟩,⟨Z2036,Z5173,Z2036,Z2036⟩,⟨Z2772,Z6214,Z2772,Z2772⟩⟩,⟨⟨(R Z747 u16 16),(R Z4048 u72 72),Z7209,(R Z747 u16 16)⟩,⟨(R u93 Z1484 93),(R Z4820 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2212,Z5498,Z2212,Z2212⟩,⟨(R Z2996 u124 124),(R Z6464 u104 104),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3317,Z6736,(R u1 Z91 1)⟩,⟨Z1116,Z4231,(R Z7531 u104 104),Z1116⟩,⟨Z1736,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1736,Z1736⟩,⟨(R u109 Z2365 109),Z5768,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z300,Z3591,Z6851,Z300⟩,⟨Z1216,Z4531,Z7671,Z1216⟩,⟨(R Z1867 u104 104),(R (R (R Z5030 u12 12) u76 76) u103 103),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2578 49),Z6030,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z508 u76 76),Z3860,Z7084,(R Z508 u76 76)⟩,⟨Z1384,Z4714,Z1384,Z1384⟩,⟨Z2052,Z5236,Z2052,Z2052⟩,⟨(R u119 Z2820 119),Z6358,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4076 u12 12) u76 76),Z7308,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1500,(R Z4848 u72 72),Z1500,Z1500⟩,⟨Z2238,Z5537,Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R Z6504 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3375,Z6772,(R u65 Z129 65)⟩,⟨Z1136,(R Z4339 u103 103),Z7554,Z1136⟩,⟨Z1783,(R (R Z4975 u12 12) u76 76),Z1783,Z1783⟩,⟨(R u109 Z2424 109),(R Z5823 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3641,(R Z6893 u104 104),(R Z347 u72 72)⟩,⟨(R u93 Z1281 93),(R Z4560 u103 103),(R Z7710 u104 104),(R u93 Z1281 93)⟩,⟨Z1945,(R (R Z5050 u12 12) u76 76),Z1945,Z1945⟩,⟨(R u60 (R u20 Z2643 20) 60),Z6078,(R u60 (R u20 Z2643 20) 60),(R u60 (R u20 Z2643 20) 60)⟩⟩,⟨⟨Z556,(R (R (R Z3975 u12 12) u72 72) u76 76),Z7112,Z556⟩,⟨Z1407,(R (R (R (R Z4743 u12 12) u72 72) u76 76) u103 103),Z1407,Z1407⟩,⟨Z2151,(R Z5290 u103 103),Z2151,Z2151⟩,⟨(R u64 Z2857 64),Z6382,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4104 u12 12) u76 76),Z7343,(R Z933 u84 84)⟩,⟨(R u93 Z1533 93),(R (R Z4876 u72 72) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2273,Z5582,Z2273,Z2273⟩,⟨(R u60 Z3067 60),Z6552,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3207 u128 128),(R Z6618 u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z997 20),Z4154,Z7494,(R u20 Z997 20)⟩,⟨(R u93 Z1591 93),(R (R Z4912 u12 12) u76 76),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2320 109),Z5700,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3463,Z6813,(R u65 Z232 65)⟩,⟨Z1177,Z4402,(R Z7605 u104 104),Z1177⟩,⟨Z1824,(R (R Z4998 u12 12) u76 76),Z1824,Z1824⟩,⟨(R u113 Z2513 113),Z5956,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z406,Z3707,Z6971,Z406⟩,⟨Z1335,Z4619,(R Z7771 u104 104),Z1335⟩,⟨Z1984,Z5143,Z1984,Z1984⟩,⟨Z2749,Z6178,Z2749,Z2749⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4019 u72 72) u103 103),Z7155,(R Z695 u16 16)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R Z4800 u72 72),(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨Z2182,Z5459,Z2182,Z2182⟩,⟨(R u60 Z2962 60),Z6432,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3273 64),Z6684,(R u65 Z63 65)⟩,⟨Z1065,Z4188,(R Z7514 u104 104),Z1065⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4930 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2337 45),Z5742,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z282,Z3538,Z6836,Z282⟩,⟨Z1204,(R Z4483 u103 103),(R Z7644 u104 104),Z1204⟩,⟨Z1846,(R (R Z5016 u12 12) u76 76),Z1846,Z1846⟩,⟨(R u113 Z2549 113),(R Z5998 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z478,Z3756,Z7039,Z478⟩,⟨Z1357,Z4671,Z7825,Z1357⟩,⟨Z2040,Z5186,Z2040,Z2040⟩,⟨Z2776,Z6242,Z2776,Z2776⟩⟩,⟨⟨(R u80 Z756 80),(R (R Z4055 u12 12) u76 76),Z7227,(R u80 Z756 80)⟩,⟨(R u93 Z1488 93),(R Z4825 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2218,Z5504,Z2218,Z2218⟩,⟨(R u60 Z3006 60),Z6470,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3323,(R Z6740 u104 104),(R u1 Z101 1)⟩,⟨Z1120,Z4247,Z7536,Z1120⟩,⟨Z1752,(R (R Z4962 u12 12) u76 76),Z1752,Z1752⟩,⟨(R u45 Z2386 45),Z5779,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z309,Z3614,(R Z6858 u104 104),Z309⟩,⟨Z1221,Z4539,Z7680,Z1221⟩,⟨Z1871,(R (R (R Z5035 u12 12) u76 76) u103 103),Z1871,Z1871⟩,⟨(R u49 Z2591 49),Z6048,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z512,Z3873,Z7088,Z512⟩,⟨Z1391,Z4719,Z1391,Z1391⟩,⟨Z2083,Z5252,Z2083,Z2083⟩,⟨(R u119 (R Z2834 u103 103) 119),Z6365,(R u119 (R Z2834 u103 103) 119),(R u119 (R Z2834 u103 103) 119)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4083 u12 12) u76 76),(R Z7312 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),(R Z4854 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2242,Z5547,Z2242,Z2242⟩,⟨(R u60 Z3054 60),Z6514,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3392,Z6794,(R u20 Z147 20)⟩,⟨Z1142,Z4351,Z7568,Z1142⟩,⟨Z1789,(R (R Z4980 u12 12) u76 76),Z1789,Z1789⟩,⟨(R Z2457 u16 16),(R Z5830 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3647,Z6906,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1293 93),Z4583,Z7725,(R u93 Z1293 93)⟩,⟨Z1949,Z5058,Z1949,Z1949⟩,⟨Z2660,Z6107,Z2660,Z2660⟩⟩,⟨⟨(R Z560 u76 76),(R Z3982 u72 72),Z7118,(R Z560 u76 76)⟩,⟨Z1411,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1411,Z1411⟩,⟨Z2158,Z5302,Z2158,Z2158⟩,⟨(R u119 Z2867 119),Z6402,(R u119 Z2867 119),(R u119 Z2867 119)⟩⟩,⟨⟨Z962,(R (R Z4108 u12 12) u76 76),Z7347,Z962⟩,⟨Z1553,(R (R Z4882 u72 72) u103 103),Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u124 124),Z5606,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u60 Z3072 60),(R Z6570 u104 104),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u109 (R u93 Z3141 93) 109),Z6580,(R u1 Z12 1)⟩,⟨(R Z984 u84 84),(R (R Z4119 u12 12) u76 76),Z7364,(R Z984 u84 84)⟩,⟨(R u29 Z1564 29),(R Z4897 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2300 45),Z5642,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3417,Z6799,(R (R Z189 u72 72) u76 76)⟩,⟨Z1147,Z4364,Z7575,Z1147⟩,⟨(R Z1812 u103 103),(R (R Z4986 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2491 49),Z5842,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z359,Z3672,Z6949,Z359⟩,⟨Z1310,(R Z4591 u103 103),Z7738,Z1310⟩,⟨Z1967,Z5092,Z1967,Z1967⟩,⟨(R (R Z2678 u84 84) u124 124),Z6122,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3995 u72 72),Z7123,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u60 Z1417 60),(R Z4758 u72 72),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2166,Z5420,Z2166,Z2166⟩,⟨Z2916,Z6410,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u119 Z3254 119),Z6632,(R u65 Z34 65)⟩,⟨(R u20 Z1002 20),Z4163,Z7501,(R u20 Z1002 20)⟩,⟨Z1606,(R (R Z4917 u12 12) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2325 109),Z5719,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z249,Z3500,(R Z6821 u104 104),Z249⟩,⟨(R u119 Z1183 119),Z4414,Z7620,(R u119 Z1183 119)⟩,⟨Z1829,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2518 113),Z5974,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3716,Z6979,(R u65 Z434 65)⟩,⟨Z1343,(R Z4636 u103 103),Z7782,Z1343⟩,⟨(R Z2001 u55 55),Z5160,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z2762,Z6188,Z2762,Z2762⟩⟩,⟨⟨(R u80 Z711 80),(R Z4034 u72 72),Z7202,(R u80 Z711 80)⟩,⟨(R u29 Z1470 29),(R (R Z4805 u72 72) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2189,Z5475,Z2189,Z2189⟩,⟨Z2989,Z6450,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 Z3278 64),Z6720,(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),Z4211,Z7522,(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4936 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2358 109),Z5749,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z293,Z3564,Z6842,Z293⟩,⟨Z1209,Z4515,Z7654,Z1209⟩,⟨Z1854,(R (R Z5022 u12 12) u76 76),Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z6008,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z495,Z3764,Z7057,Z495⟩,⟨Z1368,Z4691,Z1368,Z1368⟩,⟨Z2045,Z5221,Z2045,Z2045⟩,⟨Z2781,Z6270,Z2781,Z2781⟩⟩,⟨⟨(R u80 Z807 80),(R (R Z4066 u12 12) u76 76),Z7245,(R u80 Z807 80)⟩,⟨(R u93 Z1493 93),(R Z4836 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2224,Z5522,Z2224,Z2224⟩,⟨Z3042,Z6486,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3339,Z6752,(R u65 Z116 65)⟩,⟨Z1127,Z4318,(R Z7543 u104 104),Z1127⟩,⟨Z1760,(R (R Z4968 u12 12) u76 76),Z1760,Z1760⟩,⟨(R u45 Z2397 45),(R Z5794 u103 103),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨Z320,Z3619,Z6871,Z320⟩,⟨(R (R Z1248 u72 72) u84 84),Z4550,(R Z7697 u104 104),(R (R Z1248 u72 72) u84 84)⟩,⟨(R u109 Z1906 109),(R (R Z5041 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6058,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨(R Z534 u12 12),Z3879,Z7095,(R Z534 u12 12)⟩,⟨Z1396,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1396,Z1396⟩,⟨(R u109 Z2121 109),Z5273,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u119 (R Z2839 u103 103) 119),(R Z6370 u104 104),(R u119 (R Z2839 u103 103) 119),(R u119 (R Z2839 u103 103) 119)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4094 u12 12) u76 76),Z7318,(R u20 Z894 20)⟩,⟨(R u29 Z1510 29),(R Z4864 u72 72),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 Z2250 60),(R Z5564 u103 103),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3060 60),Z6536,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3158,Z6595,(R u65 Z21 65)⟩,⟨(R u20 Z990 20),Z4130,Z7386,(R u20 Z990 20)⟩,⟨(R u29 Z1568 29),(R (R Z4904 u12 12) u76 76),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2313 109),Z5652,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3452,Z6806,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1165,Z4379,Z7582,Z1165⟩,⟨(R Z1817 u103 103),(R (R Z4991 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2506 113),Z5856,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z366,Z3679,Z6953,Z366⟩,⟨Z1322,Z4603,(R Z7745 u104 104),Z1322⟩,⟨(R Z1971 u104 104),Z5097,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2713 113),(R Z6138 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4007 u72 72),(R Z7129 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u20 Z1424 20),(R Z4766 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2175,Z5426,Z2175,Z2175⟩,⟨(R u113 Z2933 113),(R Z6418 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3266 64),Z6656,(R u1 Z38 1)⟩,⟨(R u20 Z1006 20),Z4174,Z7505,(R u20 Z1006 20)⟩,⟨(R u80 Z1640 80),(R (R Z4923 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u45 Z2330 45),(R Z5726 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z262,Z3512,Z6826,Z262⟩,⟨(R u119 Z1190 119),Z4427,Z7634,(R u119 Z1190 119)⟩,⟨Z1833,(R (R Z5008 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u49 Z2523 49),Z5982,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3729,Z6986,(R u65 Z447 65)⟩,⟨Z1347,(R Z4648 u103 103),(R Z7797 u104 104),Z1347⟩,⟨Z2033,(R Z5168 u103 103),Z2033,Z2033⟩,⟨Z2769,(R Z6204 u104 104),Z2769,Z2769⟩⟩,⟨⟨Z724,(R Z4043 u72 72),Z7206,Z724⟩,⟨(R u29 Z1476 29),(R Z4815 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2209,(R Z5483 u103 103),Z2209,Z2209⟩,⟨(R Z2993 u124 124),Z6458,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨Z88,(R u64 (R u60 Z3282 60) 64),Z6732,Z88⟩,⟨Z1108,(R Z4223 u103 103),Z7526,Z1108⟩,⟨Z1733,(R (R Z4955 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u109 Z2362 109),Z5759,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R Z297 u72 72),Z3572,(R Z6848 u104 104),(R Z297 u72 72)⟩,⟨(R u20 Z1213 20),(R Z4523 u103 103),Z7667,(R u20 Z1213 20)⟩,⟨Z1864,(R (R Z5027 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u113 Z2558 113),Z6020,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z505,Z3830,Z7066,Z505⟩,⟨Z1380,Z4706,Z1380,Z1380⟩,⟨Z2049,Z5231,Z2049,Z2049⟩,⟨(R u119 Z2815 119),Z6352,(R u119 Z2815 119),(R u119 Z2815 119)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4071 u12 12) u76 76),Z7275,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1497 93),(R Z4843 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2235,(R Z5534 u103 103),Z2235,Z2235⟩,⟨(R Z3046 u124 124),Z6498,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3357,Z6758,(R u65 Z126 65)⟩,⟨Z1133,Z4334,Z7549,Z1133⟩,⟨Z1765,(R (R Z4972 u12 12) u76 76),Z1765,Z1765⟩,⟨(R u109 Z2412 109),Z5807,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z325,Z3635,Z6887,Z325⟩,⟨(R (R Z1253 u72 72) u84 84),Z4556,(R Z7705 u104 104),(R (R Z1253 u72 72) u84 84)⟩,⟨Z1937,(R (R Z5046 u12 12) u76 76),Z1937,Z1937⟩,⟨(R u113 Z2616 113),Z6066,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z551,Z3884,Z7107,Z551⟩,⟨Z1403,(R (R (R Z4740 u12 12) u72 72) u76 76),Z1403,Z1403⟩,⟨Z2136,(R Z5286 u103 103),Z2136,Z2136⟩,⟨(R u64 Z2854 64),Z6376,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4099 u12 12) u76 76),Z7334,(R Z930 u84 84)⟩,⟨(R u93 Z1530 93),(R Z4872 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2264 u12 12),Z5577,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u64 (R u60 Z3064 60) 64),Z6546,(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3202,(R Z6608 u104 104),(R u65 Z25 65)⟩,⟨(R u20 Z994 20),Z4147,Z7491,(R u20 Z994 20)⟩,⟨(R u93 Z1582 93),(R (R Z4909 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2317 109),Z5693,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R Z6810 u104 104),(R u65 Z221 65)⟩,⟨(R Z1172 u55 55),(R Z4390 u103 103),Z7592,(R Z1172 u55 55)⟩,⟨Z1821,(R (R Z4995 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u113 Z2510 113),Z5868,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3689,Z6959,(R Z377 u16 16)⟩,⟨Z1330,Z4615,Z7761,Z1330⟩,⟨Z1975,Z5136,Z1975,Z1975⟩,⟨Z2734,Z6152,Z2734,Z2734⟩⟩,⟨⟨(R Z692 u16 16),(R Z4015 u72 72),(R Z7145 u104 104),(R Z692 u16 16)⟩,⟨Z1440,(R Z4782 u72 72),Z1440,Z1440⟩,⟨Z2179,Z5445,Z2179,Z2179⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u64 (R u60 Z3270 60) 64),Z6678,(R u1 Z44 1)⟩,⟨(R u20 Z1013 20),Z4184,Z7510,(R u20 Z1013 20)⟩,⟨(R u80 Z1649 80),(R (R Z4927 u12 12) u76 76),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u45 Z2334 45),Z5734,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z269,Z3531,Z6832,Z269⟩,⟨Z1201,Z4452,Z7640,Z1201⟩,⟨Z1837,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z5992,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z465,Z3738,(R Z7009 u104 104),Z465⟩,⟨Z1354,Z4659,(R Z7805 u104 104),Z1354⟩,⟨Z2037,Z5182,Z2037,Z2037⟩,⟨Z2773,Z6224,Z2773,Z2773⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4050 u12 12) u76 76),Z7210,(R Z748 u16 16)⟩,⟨(R u93 Z1485 93),(R Z4821 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2213,Z5499,Z2213,Z2213⟩,⟨(R Z2998 u124 124),Z6466,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3319,Z6737,(R u1 Z92 1)⟩,⟨Z1117,Z4235,Z7532,Z1117⟩,⟨Z1749,(R (R Z4959 u12 12) u76 76),Z1749,Z1749⟩,⟨(R u45 Z2383 45),Z5770,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z302,Z3594,Z6853,Z302⟩,⟨Z1217,Z4534,Z7675,Z1217⟩,⟨Z1868,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1868,Z1868⟩,⟨(R u49 Z2579 49),Z6032,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z509 u76 76),Z3861,Z7085,(R Z509 u76 76)⟩,⟨Z1385,Z4715,Z1385,Z1385⟩,⟨Z2053,Z5240,Z2053,Z2053⟩,⟨(R u119 Z2822 119),Z6360,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4078 u12 12) u76 76),Z7309,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),(R Z4850 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2239,Z5538,Z2239,Z2239⟩,⟨(R Z3050 u124 124),Z6506,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3382,Z6773,(R u65 Z130 65)⟩,⟨Z1137,(R Z4340 u103 103),Z7555,Z1137⟩,⟨Z1786,(R (R Z4977 u12 12) u76 76),Z1786,Z1786⟩,⟨Z2435,(R Z5824 u103 103),Z2435,Z2435⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3642,Z6894,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1286 93),Z4563,Z7712,(R u93 Z1286 93)⟩,⟨Z1946,(R (R Z5052 u12 12) u76 76),Z1946,Z1946⟩,⟨(R u60 Z2645 60),Z6080,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z557,(R (R (R Z3976 u12 12) u72 72) u76 76),Z7113,Z557⟩,⟨Z1408,(R (R (R Z4744 u12 12) u72 72) u76 76),Z1408,Z1408⟩,⟨Z2152,(R Z5291 u103 103),Z2152,Z2152⟩,⟨(R u64 Z2858 64),Z6384,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z934,(R (R Z4105 u12 12) u76 76),Z7344,Z934⟩,⟨(R u93 Z1534 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2279,Z5593,Z2279,Z2279⟩,⟨(R u64 (R u60 Z3069 60) 64),Z6560,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3208 u128 128),(R Z6620 u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z998 20),Z4155,Z7495,(R u20 Z998 20)⟩,⟨(R u93 Z1592 93),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2321 109),Z5701,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3464,Z6815,(R u65 Z233 65)⟩,⟨(R u119 Z1178 119),Z4403,(R Z7606 u104 104),(R u119 Z1178 119)⟩,⟨Z1825,(R (R Z5000 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2514 113),Z5958,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3708,Z6973,(R u1 Z408 1)⟩,⟨Z1336,Z4620,(R Z7773 u104 104),Z1336⟩,⟨Z1986,Z5146,Z1986,Z1986⟩,⟨Z2750,Z6180,Z2750,Z2750⟩⟩,⟨⟨Z696,(R (R Z4020 u72 72) u103 103),Z7156,Z696⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R Z4801 u72 72),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨Z2183,Z5460,Z2183,Z2183⟩,⟨Z2965,Z6438,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u64 Z3274 64),Z6713,(R u65 Z64 65)⟩,⟨(R u93 Z1070 93),Z4194,Z7515,(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4931 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2338 45),Z5743,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z283,Z3540,Z6837,Z283⟩,⟨Z1205,Z4495,Z7645,Z1205⟩,⟨Z1847,(R (R Z5017 u12 12) u76 76),Z1847,Z1847⟩,⟨(R u113 Z2550 113),(R Z6000 u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3758,Z7042,(R Z480 u12 12)⟩,⟨Z1358,Z4675,Z7835,Z1358⟩,⟨Z2041,Z5192,Z2041,Z2041⟩,⟨Z2777,Z6246,Z2777,Z2777⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z4056 u12 12) u76 76),Z7238,(R u80 Z758 80)⟩,⟨(R u93 Z1489 93),(R Z4827 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2219,Z5505,Z2219,Z2219⟩,⟨(R u60 Z3009 60),Z6472,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3325,Z6741,(R u1 Z102 1)⟩,⟨Z1121,Z4250,Z7537,Z1121⟩,⟨Z1755,(R (R Z4964 u12 12) u76 76),Z1755,Z1755⟩,⟨(R u45 Z2393 45),Z5788,(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨Z310,Z3615,(R Z6860 u104 104),Z310⟩,⟨Z1229,Z4540,Z7688,Z1229⟩,⟨(R u45 Z1873 45),(R (R Z5036 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u119 (R u113 Z2602 113) 119),Z6050,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z525,Z3874,Z7089,Z525⟩,⟨Z1392,Z4730,Z1392,Z1392⟩,⟨(R u45 Z2084 45),Z5256,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u119 Z2835 119),Z6366,(R u119 Z2835 119),(R u119 Z2835 119)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4084 u12 12) u76 76),Z7313,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),(R Z4855 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2243,(R Z5551 u103 103),Z2243,Z2243⟩,⟨(R u60 Z3055 60),Z6516,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3393,Z6795,(R u20 Z153 20)⟩,⟨Z1143,Z4352,(R Z7570 u104 104),Z1143⟩,⟨Z1799,(R (R Z4981 u12 12) u76 76),Z1799,Z1799⟩,⟨(R u80 Z2468 80),(R Z5831 u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩⟩,⟨⟨(R Z352 u103 103),Z3649,Z6918,(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),Z4584,(R Z7733 u104 104),(R u93 Z1299 93)⟩,⟨Z1950,Z5064,Z1950,Z1950⟩,⟨Z2666,Z6114,Z2666,Z2666⟩⟩,⟨⟨(R Z561 u76 76),(R Z3983 u72 72),Z7119,(R Z561 u76 76)⟩,⟨Z1412,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1412,Z1412⟩,⟨Z2159,Z5306,Z2159,Z2159⟩,⟨(R u119 Z2870 119),Z6404,(R u119 Z2870 119),(R u119 Z2870 119)⟩⟩,⟨⟨Z979,(R (R Z4114 u12 12) u76 76),Z7348,Z979⟩,⟨(R u29 Z1554 29),(R Z4883 u72 72),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2294 u76 76) u124 124),Z5608,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3076 60),(R Z6572 u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39395 ok39395)
