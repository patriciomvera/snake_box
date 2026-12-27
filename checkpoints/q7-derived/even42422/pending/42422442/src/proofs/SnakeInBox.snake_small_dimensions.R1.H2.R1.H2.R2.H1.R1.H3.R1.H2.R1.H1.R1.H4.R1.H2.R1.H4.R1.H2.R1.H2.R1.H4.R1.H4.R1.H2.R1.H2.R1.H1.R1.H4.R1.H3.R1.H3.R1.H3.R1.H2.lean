import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s25879 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 9298077831044803428376) (lf 1351717) (lf 1351717)) (node (lf 106115624304824) (lf 1130494776941264932) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 972867688056160292) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268778631) (lf 1143993478645571600) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 123157382692916) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 891820483057057819) (lf 130305886871693) (lf 130305886871693)) (lf 1949904)) (node (node (lf 5435957261) (lf 954870335063883822) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 8265060179407863906358) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587207) (lf 7969732104954111623176) (lf 48934106587207) (lf 48934106587207)) (lf 2089211)) (node (node (lf 7896026202252887867526) (lf 7084333429808762830864) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 137998104920076) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 828743699055116308) (lf 6510321749) (lf 6510321749)) (lf 3506477))) (node (node (node (lf 1204363) (lf 3178857) (lf 1204363) (lf 1204363)) (node (lf 819750800901554310) (lf 138548935098396) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 11953940565911115702338) (lf 1130504672680280102) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16040911047) (lf 972868785957175334) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 10469531676) (lf 42334217805837) (lf 42334217805837)) (node (lf 91276186993368266130636814) (lf 116561923440716) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879407054918) (lf 1130517868967493702) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 16443662517)) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 31339772698647) (lf 9372081002112122585152) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 7969822176946659196936) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70927023792239)) (node (node (lf 5972893705) (lf 8265105194513416765456) (lf 5972893705) (lf 5972893705)) (node (lf 2056383) (lf 1130494775464869902) (lf 2056383) (lf 2056383)) (node (lf 14832738461) (lf 828744798566744086) (lf 14832738461) (lf 14832738461)) (lf 3277113))) (node (node (node (lf 11074084997) (lf 3342711) (lf 11074084997) (lf 11074084997)) (node (lf 3288637449) (lf 9298023790048298139676) (lf 3288637449) (lf 3288637449)) (node (lf 14564253893) (lf 101165472088112) (lf 14564253893) (lf 14564253893)) (node (lf 68726792478797) (lf 114357799878704) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112710479093893) (lf 11678277678) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719377) (lf 7527055302971760164908) (lf 3288719377) (lf 3288719377)) (node (lf 1712273) (lf 118757658525784) (lf 1712273) (lf 1712273)) (lf 69826975031351)) (node (node (lf 99516339626131) (lf 1135030259721961539) (lf 99516339626131) (lf 99516339626131)) (node (lf 7010591510958326464662) (lf 747682759421771784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777879) (lf 76972793659404) (lf 1777879) (lf 1777879)) (lf 3219847)) (node (node (lf 972878684850651272) (lf 94568200896536) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 747682760227078164) (lf 4094009373) (lf 4094009373)) (node (lf 70925010280529) (lf 747687706687225892) (lf 70925010280529) (lf 70925010280529)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 15772016811) (lf 138550008840236) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 138004682096688) (lf 7181279307) (lf 7181279307)) (node (lf 9298226494919463764140) (lf 9076861048134287851600) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 79174434898054) (lf 15033983072) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 9371810776238875213870) (lf 1482805) (lf 1482805)) (node (lf 64327403610133) (lf 1099008061853302892) (lf 64327403610133) (lf 64327403610133)) (lf 140204310192311)) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 85221278810120) (lf 4362543129) (lf 4362543129)) (node (lf 1827037) (lf 7969741115451901263886) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 4362313753) (lf 7084333434206809341976) (lf 4362313753) (lf 4362313753)) (node (lf 8523358271) (lf 747682760361295894) (lf 8523358271) (lf 8523358271)) (node (lf 1925351) (lf 7674728330355460833316) (lf 1925351) (lf 1925351)) (lf 3359055)))) (node (node (node (node (lf 548871) (lf 3473755) (lf 548871) (lf 548871)) (node (lf 125906229502117) (lf 9371909843336049639448) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953551032) (lf 882795697320525860) (lf 12953551032) (lf 12953551032)) (node (lf 16443547845) (lf 1107975676877520932) (lf 16443547845) (lf 16443547845))) (node (node (lf 10268844169) (lf 13087473688) (lf 10268844169) (lf 10268844169)) (node (lf 130304812884109) (lf 112162400469046) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898132676) (lf 1130517868833275972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577896691)) (node (node (lf 44533509398537) (lf 1008905283517022260) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973625493) (lf 8265060184905422045248) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 747672308155727880) (lf 65426780905495) (lf 65426780905495)) (lf 70926889558125)) (node (node (lf 1677910037) (lf 8264952072126085890064) (lf 1677910037) (lf 1677910037)) (node (lf 417819) (lf 936833944040112140) (lf 417819) (lf 417819)) (node (lf 6241820749) (lf 7969822183543728963604) (lf 6241820749) (lf 6241820749)) (lf 3457327))) (node (node (node (lf 1597587) (lf 3309929) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 8264916049926136627228) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295867589) (lf 1130512369261789222) (lf 14295867589) (lf 14295867589)) (node (lf 15503777959) (lf 882806686598234160) (lf 15503777959) (lf 15503777959))) (node (node (lf 86321394720907) (lf 810737553593761820) (lf 86321394720907) (lf 86321394720907)) (node (lf 131404458746023) (lf 139651667968076) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223437) (lf 1062958374113345606) (lf 6510223437) (lf 6510223437)) (lf 16980549861)) (node (node (lf 14161191059) (lf 963882476215304259) (lf 14161191059) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 9371954907919625748556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287348761) (lf 972852294893371400) (lf 53332287348761) (lf 53332287348761)) (lf 115457101795695841518534718)) (node (node (lf 101715094462601) (lf 85772107743256) (lf 101715094462601) (lf 101715094462601)) (node (lf 1400987) (lf 1130504671069667342) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 1107967979624464406) (lf 6510338135) (lf 6510338135)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 3375485) (lf 13221601413) (lf 13221601413)) (node (lf 7046733833) (lf 9298122869240100470812) (lf 7046733833) (lf 7046733833)) (node (lf 14564253833) (lf 108862053597232) (lf 14564253833) (lf 14564253833)) (node (lf 15906726093) (lf 8590786608) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046280383705464964) (lf 12215148598) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 7896071249239915102252) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 1130537661385048152) (lf 14430150867) (lf 14430150867)) (lf 16577880279)) (node (node (lf 117108525703317) (lf 6420151563962208682000) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651826838) (lf 828747552714588168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777877) (lf 6051207674188580175886) (lf 1777877) (lf 1777877)) (lf 3318163)) (node (node (lf 1269899) (lf 105563317338136) (lf 1269899) (lf 1269899)) (node (lf 12953559213) (lf 1130511268542185492) (lf 12953559213) (lf 12953559213)) (node (lf 106390194929471084095537232) (lf 936838887815643172) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 9664225296) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 105564793733166) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 138005219033136) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 9076861052532334362712) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187857) (lf 783720904101576748) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 8265096203806836424750) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 630578717843881992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443449529)) (node (node (lf 84023517546404981246148614) (lf 95667175669776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1071941932593037320) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 9002983963562884136974) (lf 1810587) (lf 1810587)) (lf 3440925)) (node (node (lf 6510092317) (lf 7084360455804573614104) (lf 6510092317) (lf 6510092317)) (node (lf 12953575607) (lf 137998776008726) (lf 12953575607) (lf 12953575607)) (node (lf 1990891) (lf 891802893152731172) (lf 1990891) (lf 1990891)) (lf 3244369)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 1026919682161262724) (lf 95667980976156) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 90170356203556) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 91266444820518) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 864774695835664408) (lf 9597722763) (lf 9597722763)) (node (lf 1062952877763674252) (lf 138550679928886) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854107422429315212) (lf 138001863475268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16309182643)) (node (node (lf 114908697059465) (lf 918834384642531382) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702322458773) (lf 8265096213702441074752) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 9002758780282980319240) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672121417788)) (node (node (lf 5972893719) (lf 7527136352371890192400) (lf 5972893719) (lf 5972893719)) (node (lf 1564861) (lf 1130533258238197772) (lf 1564861) (lf 1564861)) (node (lf 6241755165) (lf 1107966880784498708) (lf 6241755165) (lf 6241755165)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 7046750245) (lf 8264925057125391384604) (lf 7046750245) (lf 7046750245)) (node (lf 1630279) (lf 972868789379727398) (lf 1630279) (lf 1630279)) (node (lf 109412288176133265261412394) (lf 101162049536048) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 112710479093899) (lf 963856087936163868) (lf 112710479093899) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 139652204838996) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060496) (lf 1130538759688732742) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 16443547829)) (node (node (lf 29139004497941) (lf 963886874261880899) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407757334) (lf 698134917183275016) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549291054346977304) (lf 6051207673089068548108) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 1148555359906676926)) (node (node (lf 119307280490633) (lf 6715317487938654404632) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548349) (lf 85221681463310) (lf 1548349) (lf 1548349)) (node (lf 8523604055) (lf 747687701318516772) (lf 8523604055) (lf 8523604055)) (lf 3375425))) (node (node (node (lf 7231862348606289805445) (lf 3473789) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7046897673) (lf 95669054717996) (lf 7046897673) (lf 7046897673)) (node (lf 14564335753) (lf 118753161773083) (lf 14564335753) (lf 14564335753)) (node (lf 15906676941) (lf 936849884542795832) (lf 15906676941) (lf 15906676941))) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 9371864818334892130348) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 130852286480488) (lf 14430134419) (lf 14430134419)) (lf 17114783927)) (node (node (lf 99516339626117) (lf 7822104113566684741648) (lf 99516339626117) (lf 99516339626117)) (node (lf 3825655861) (lf 1130511267736879112) (lf 3825655861) (lf 3825655861)) (node (lf 15101272217) (lf 7231862345302922264590) (lf 15101272217) (lf 15101272217)) (lf 3547567)) (node (node (lf 103914386137229) (lf 123155503644696) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 1130522263658627092) (lf 12685058205) (lf 12685058205)) (node (lf 123709823844560) (lf 1071946878650023972) (lf 123709823844560) (lf 123709823844560)) (lf 3293511))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 13355901063) (lf 13355901063)) (node (lf 59926672416781) (lf 123156980039726) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551661581) (lf 936849887965347896) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203773485231) (lf 9076870070726705397868) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 864785690951942188) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 7527136372163099492404) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 9002650693891923230728) (lf 134704470204565) (lf 134704470204565)) (lf 135256306548920)) (node (node (lf 100615582834823) (lf 112159850332176) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288703129) (lf 1107970729612066824) (lf 106115288703129) (lf 106115288703129)) (node (lf 1826971) (lf 7305649324896429572116) (lf 1826971) (lf 1826971)) (lf 3211553)) (node (node (lf 6510092305) (lf 8264961083723387158552) (lf 6510092305) (lf 6510092305)) (node (lf 17114325175) (lf 1130517865746268182) (lf 17114325175) (lf 17114325175)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069)) (lf 3473749)))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 112160655638556) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 91262686642203) (lf 1728707) (lf 1728707)) (node (lf 7449927719) (lf 828753597881057318) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155085) (lf 1008895936929988632) (lf 1155085) (lf 1155085)) (node (lf 26941189349391) (lf 117660629778496) (lf 26941189349391) (lf 26941189349391)) (node (lf 5436399631) (lf 1130534361507938372) (lf 5436399631) (lf 5436399631)) (lf 13724936101522781798484)) (node (node (lf 936828446616682632) (lf 918839882200670272) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002839869819446395028) (lf 9298122889031309770816) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 972852292208689160) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1139548161054572732)) (node (node (lf 3825410069) (lf 9371810759746200797200) (lf 3825410069) (lf 3825410069)) (node (lf 2056381) (lf 1130485979371716622) (lf 2056381) (lf 2056381)) (node (lf 14832804045) (lf 7969732112650693017622) (lf 14832804045) (lf 14832804045)) (lf 3359031))) (node (node (node (lf 4630683653) (lf 3162487) (lf 4630683653) (lf 4630683653)) (node (lf 3825524745) (lf 8264961085922410414108) (lf 3825524745) (lf 3825524745)) (node (lf 15503909063) (lf 1130533259983028262) (lf 15503909063) (lf 15503909063)) (node (lf 16040943819) (lf 101163660148784) (lf 16040943819) (lf 16040943819))) (node (node (lf 95118293082253) (lf 1144003926019784732) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719405) (lf 138553498501216) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 138002668781648) (lf 15101206733) (lf 15101206733)) (lf 139104664330421)) (node (node (lf 83418980732527781374738436) (lf 1144030862041055299) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101717107859607) (lf 1130484879457419272) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441764505) (lf 828739301008605196) (lf 119311441764505) (lf 119311441764505)) (lf 70927023611969)) (node (node (lf 972861642219094152) (lf 7895909108658213191704) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8389140541) (lf 1071941932995690510) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 7969741127546529169444) (lf 17114587351) (lf 17114587351)) (lf 3522881))) (node (node (node (lf 4764803079) (lf 3383707) (lf 4764803079) (lf 4764803079)) (node (lf 11745468587) (lf 112161729380396) (lf 11745468587) (lf 11745468587)) (node (lf 118760544960648) (lf 16845176880) (lf 118760544960648) (lf 118760544960648)) (node (lf 15906480301) (lf 891820485338775620) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 14227767363) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282388627) (lf 8264952088618760306734) (lf 12282388627) (lf 12282388627)) (node (lf 64327403610195) (lf 138005219033192) (lf 64327403610195) (lf 64327403610195)) (lf 140204310421719)) (node (node (lf 7822122132367603810436) (lf 9371630615761105649680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825655833) (lf 936833943771676680) (lf 3825655833) (lf 3825655833)) (node (lf 761883) (lf 8781388847497343172622) (lf 761883) (lf 761883)) (lf 3244301)) (node (node (lf 990895282651873428) (lf 7527046284777389129752) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980091037) (lf 1071941933398343700) (lf 16980091037) (lf 16980091037)) (node (lf 1892581) (lf 7305739405685070168100) (lf 1892581) (lf 1892581)) (lf 3440973))) (node (node (node (lf 1677860873) (lf 954842291477438480) (lf 1677860873) (lf 1677860873)) (node (lf 90673421184014633310388236) (lf 105565196386356) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 138001058168888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 15973843152)) (node (node (lf 1140957193) (lf 1008900885470511148) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025196665124454420) (lf 9298167918430513791028) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9002984002601856041108) (lf 675614714117668872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1040507)) (node (node (lf 118209782145159) (lf 138548129792016) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845495992472) (lf 738675560435449868) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 2056395) (lf 738671711339446292) (lf 2056395) (lf 2056395)) (lf 3375405)) (node (node (lf 1351843) (lf 9298023787849274884120) (lf 1351843) (lf 1351843)) (node (lf 4362543153) (lf 1062934734277804054) (lf 4362543153) (lf 4362543153)) (node (lf 7047258149) (lf 9076734923155465437220) (lf 7047258149) (lf 7047258149)) (lf 3408215))))) (node (node (node (node (node (lf 90117) (lf 3359067) (lf 90117) (lf 90117)) (node (lf 3557138469) (lf 7896161310237346398232) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 90163174998043) (lf 106115624304824) (lf 106115624304824)) (node (lf 16443613413) (lf 1071946878650482724) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122371432581) (lf 734172511369134104) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125901) (lf 138550545711156) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 891820488761327684) (lf 130306155323533) (lf 130306155323533)) (lf 1933520)) (node (node (lf 44533509398541) (lf 864790095440904244) (lf 44533509398541) (lf 44533509398541)) (node (lf 134702322573461) (lf 8265096208204882935862) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 738665112659066888) (lf 65426915254343) (lf 65426915254343)) (lf 2056435)) (node (node (lf 963870386017198214) (lf 7527055287578597376016) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516139) (lf 882790748511567884) (lf 516139) (lf 516139)) (node (lf 6510321741) (lf 81370840170516) (lf 6510321741) (lf 6510321741)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3211625) (lf 1335435) (lf 1335435)) (node (lf 1035927981531652258) (lf 139648446742556) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 11953868503918561476612) (lf 882796796832153638) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911015) (lf 972868787567788070) (lf 16040911015) (lf 16040911015))) (node (node (lf 80999653353768227677749252) (lf 13087506460) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91277957943850287122169894) (lf 117661435084876) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12322848423588385046542) (lf 972886377069330459) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 139104664576213)) (node (node (lf 1543675923) (lf 1135012667535679552) (lf 1543675923) (lf 1543675923)) (node (lf 65424767508519) (lf 8265096220299510841420) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777753) (lf 828737105206640648) (lf 1777753) (lf 1777753)) (lf 115457138711704186634747998)) (node (node (lf 5973155865) (lf 9298167898639304491024) (lf 5973155865) (lf 5973155865)) (node (lf 1466539) (lf 85221681004558) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 82470351798294) (lf 16980353181) (lf 16980353181)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 7046832165) (lf 9371810766343270563868) (lf 7046832165) (lf 7046832165)) (node (lf 13356277897) (lf 138001057775664) (lf 13356277897) (lf 13356277897)) (node (lf 68726792233005) (lf 118754235842608) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112711552966797) (lf 11677491246) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622097) (lf 8264925065921484406828) (lf 35737416622097) (lf 35737416622097)) (node (lf 15101206673) (lf 138003205652568) (lf 15101206673) (lf 15101206673)) (lf 13798732086116386390102)) (node (node (lf 117108525670547) (lf 1144037459110920259) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 1130494775062216712) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14564384921) (lf 1107962482066325516) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 237595) (lf 95667712540696) (lf 237595) (lf 237595)) (node (lf 8389107757) (lf 85222083657748) (lf 8389107757) (lf 8389107757)) (node (lf 6510288977) (lf 828752495148138532) (lf 6510288977) (lf 6510288977)) (lf 3260741))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 8633859947400709554314) (lf 139649520484396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 134150821412912) (lf 13758980235) (lf 13758980235)) (node (lf 1957999) (lf 1062963869859545168) (lf 1957999) (lf 1957999))) (node (node (lf 95667176464522) (lf 16912769148) (lf 95667176464522) (lf 95667176464522)) (node (lf 31339638579237) (lf 7822338317239982850094) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 1130537662727225452) (lf 64327135043605) (lf 64327135043605)) (lf 9372058511608756486326)) (node (node (lf 47832447000599) (lf 9297861653864642740240) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511056563710617616408) (lf 137997836943368) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810643) (lf 972855590743572494) (lf 1810643) (lf 1810643)) (lf 3326231)) (node (node (lf 6509797401) (lf 7527055291976643887128) (lf 6509797401) (lf 6509797401)) (node (lf 4228309039) (lf 1130494776001740822) (lf 4228309039) (lf 4228309039)) (node (lf 1990887) (lf 7969876235535350530084) (lf 1990887) (lf 1990887)) (lf 3408207)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 810742502000967812) (lf 9298167903037351002136) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 891802896575283236) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 828753594659766310) (lf 16443547813) (lf 16443547813))) (node (node (lf 684626317392527492) (lf 774708756306296856) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8117504253868195217548) (lf 972885277557686299) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16443662547)) (node (node (lf 5436219409) (lf 1008905279020490804) (lf 5436219409) (lf 5436219409)) (node (lf 134702591025317) (lf 9298077853035035983936) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151174) (lf 6789149491433807593480) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 114852675792889672658419804)) (node (node (lf 13745439023113) (lf 9297969740255699828752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1007667) (lf 85221547245580) (lf 1007667) (lf 1007667)) (node (lf 8389369941) (lf 972858891963138068) (lf 8389369941) (lf 8389369941)) (lf 3522863))) (node (node (node (lf 7158066364012550996100) (lf 3506539) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288653861) (lf 9297933718055750565916) (lf 3288653861) (lf 3288653861)) (node (lf 13758931077) (lf 936839992360697894) (lf 13758931077) (lf 13758931077)) (node (lf 1108016365720617126) (lf 891813885987192880) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95117487743115) (lf 864780749122306076) (lf 95117487743115) (lf 95117487743115)) (node (lf 131403384938639) (lf 117661971955796) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448785) (lf 1130533262130511942) (lf 5436448785) (lf 5436448785)) (lf 16980549845)) (node (node (lf 14161207443) (lf 1008918473160097859) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 9371954912317672259668) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287332377) (lf 74775381475336) (lf 53332287332377) (lf 53332287332377)) (lf 1148555360443678942)) (node (node (lf 119307280507017) (lf 6346382606463792283672) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056363) (lf 882790748645785614) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 82471962411030) (lf 794719) (lf 794719)) (lf 3506491))) (node (node (node (lf 11074183301) (lf 3391869) (lf 11074183301) (lf 11074183301)) (node (lf 3825606665) (lf 9371909845535072895004) (lf 3825606665) (lf 3825606665)) (node (lf 14564335813) (lf 138001997414448) (lf 14564335813) (lf 14564335813)) (node (lf 15906726061) (lf 1108015258624950320) (lf 15906726061) (lf 15906726061))) (node (node (lf 7527046286980976582794) (lf 12214362166) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 4362477585) (lf 8265006130714777223212) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 118755846455323) (lf 16309199059) (lf 16309199059)) (lf 16577880247)) (node (node (lf 99516071190661) (lf 6715299469142098378768) (lf 99516071190661) (lf 99516071190661)) (node (lf 9076653868811560468630) (lf 1130504670667014152) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 6125057700878335901710) (lf 14564368537) (lf 14564368537)) (lf 3350935)) (node (node (lf 1286173) (lf 112160387203096) (lf 1286173) (lf 1286173)) (node (lf 12953559197) (lf 1130512368053829652) (lf 12953559197) (lf 12953559197)) (node (lf 1013431976714764496) (lf 972867685371478052) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 13087408144) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 112161863598126) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 8590327835) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 1062968267906056280) (lf 17114718439) (lf 17114718439))) (node (node (lf 1140973581) (lf 810742501865848876) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 8265105211006091182126) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 7674476113383164837896) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16510779608)) (node (node (lf 10256777044238889312262) (lf 98965710602256) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115288719513) (lf 1130534357481406472) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827027) (lf 9076861011850404134926) (lf 1827027) (lf 1827027)) (lf 3473693)) (node (node (lf 4362280977) (lf 8264952076524132401176) (lf 4362280977) (lf 4362280977)) (node (lf 12953575599) (lf 1130504671606538262) (lf 12953575599) (lf 12953575599)) (node (lf 1925315) (lf 8707755005684329529380) (lf 1925315) (lf 1925315)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (node (lf 8412526040113556504708) (lf 98966515908636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 137999715991588) (lf 1614019) (lf 1614019)) (node (lf 7986815079) (lf 1098969576328527910) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476770955) (lf 918817891968114712) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 139650191573046) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898083468) (lf 1062957274601717828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9224480056519836713138)) (node (node (lf 114908697043081) (lf 1008906383028650038) (lf 114908697043081) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 9298113881832055013440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 747672313524437000) (lf 119311441649815) (lf 119311441649815)) (lf 114852565098911132447113276)) (node (node (lf 48929945346057) (lf 7822284257551779889168) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 1071941932861472780) (lf 1548467) (lf 1548467)) (node (lf 8389369885) (lf 738672805482364950) (lf 8389369885) (lf 8389369885)) (lf 3473717))) (node (node (node (lf 4630585349) (lf 3195253) (lf 4630585349) (lf 4630585349)) (node (lf 3825606695) (lf 8264952078723155656732) (lf 3825606695) (lf 3825606695)) (node (lf 6912925767) (lf 91269867831334) (lf 6912925767) (lf 6912925767)) (node (lf 16040960235) (lf 1062950674377408560) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 963877533110681628) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071961176664260750) (lf 123159664394326) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 15101206733) (lf 972891874627551259) (lf 15101206733) (lf 15101206733)) (lf 16443416757)) (node (node (lf 46731190542357) (lf 963886881576763476) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 698136016694919176) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346960920) (lf 738667307924226060) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 9408965512754617893054)) (node (node (lf 119309428007061) (lf 7084252369413516525592) (lf 119309428007061) (lf 119309428007061)) (node (lf 4362575925) (lf 137998239596558) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 6789149506826970382372) (lf 1040479) (lf 1040479)) (lf 3408193))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (node (lf 10920724719606016802824) (lf 98967589650476) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 118761216065732) (lf 118757658394672) (lf 118761216065732) (lf 118761216065732)) (node (lf 15906676909) (lf 972878681561825336) (lf 15906676909) (lf 15906676909))) (node (node (lf 3154255887) (lf 13087801408) (lf 3154255887) (lf 3154255887)) (node (lf 12282405043) (lf 8265096202707324796972) (lf 12282405043) (lf 12282405043)) (node (lf 16309182611) (lf 138004682096744) (lf 16309182611) (lf 16309182611)) (lf 16577781975)) (node (node (lf 117108525670533) (lf 7895891089861657165840) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772813337) (lf 891787497707888648) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777817) (lf 7305649321597894688782) (lf 1777817) (lf 1777817)) (lf 3178761)) (node (node (lf 121506572181645) (lf 138548666662936) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091061) (lf 85222084116500) (lf 16980091061) (lf 16980091061)) (node (lf 942181) (lf 1098968476816900132) (lf 942181) (lf 942181)) (lf 3342663))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 138550143057966) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947140) (lf 1130517868027969592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452463) (lf 9076897092324469669996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288473615) (lf 918828892922937388) (lf 3288473615) (lf 3288473615)) (node (lf 93089501971846011145191444) (lf 7896071253637961613364) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406084) (lf 6051198663690790535176) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16510550200)) (node (node (lf 118207768879239) (lf 116557896908816) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526453) (lf 1130538755527983112) (lf 12953526453) (lf 12953526453)) (node (lf 1728715) (lf 7674584206371291693076) (lf 1728715) (lf 1728715)) (lf 3326245)) (node (node (lf 1297071878934036496) (lf 7527136356769936703512) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 17114325167) (lf 1130522263792844822) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 936838889426518052) (lf 7315726437) (lf 7315726437)) (lf 3490133)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 116558702215196) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 91269867372582) (lf 1613893) (lf 1613893)) (node (lf 7986798663) (lf 7305793449980110340134) (lf 7986798663) (lf 7986798663))) (node (node (lf 24740957921293) (lf 1134996726496591896) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189316623) (lf 123158187999296) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449747471) (lf 1130537660042870852) (lf 7449747471) (lf 7449747471)) (lf 13724904574675183108148)) (node (node (lf 114358941237388) (lf 954868685058244672) (lf 114358941237388) (lf 114358941237388)) (node (lf 9002857884217955877012) (lf 9371909865326282195008) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 74773770403848) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1139548160517701820)) (node (node (lf 5972893717) (lf 7822338300747308433424) (lf 5972893717) (lf 5972893717)) (node (lf 1564851) (lf 738675560569667598) (lf 1564851) (lf 1564851)) (node (lf 16980353237) (lf 747680004737122326) (lf 16980353237) (lf 16980353237)) (lf 3408183))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 7046897703) (lf 7822284264148849655836) (lf 7046897703) (lf 7046897703)) (node (lf 14430036103) (lf 1071947981182058534) (lf 14430036103) (lf 14430036103)) (node (lf 16040943787) (lf 108858631045168) (lf 16040943787) (lf 16040943787))) (node (node (lf 112710479126669) (lf 11544059948) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 139653010145376) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432081) (lf 1062963871671484496) (lf 14027432081) (lf 14027432081)) (lf 9298262528114529304756)) (node (node (lf 86321931657363) (lf 1008923970718318659) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669479) (lf 698140414741495816) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 882782497342357516) (lf 15101272279) (lf 15101272279)) (lf 70926889394241)) (node (node (lf 972878684850667668) (lf 8264843990133075312664) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4094074925) (lf 1130534357884059662) (lf 4094074925) (lf 4094074925)) (node (lf 139653010940118) (lf 747687705076613156) (lf 139653010940118) (lf 139653010940118)) (lf 3547567))) (node (node (node (lf 1543626759) (lf 3408255) (lf 1543626759) (lf 1543626759)) (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 118761216065672) (lf 129752774836272) (lf 118761216065672) (lf 118761216065672)) (node (lf 139104127590605) (lf 891820486949388356) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 7084369475098456277038) (lf 16308953267) (lf 16308953267)) (node (lf 64327135158341) (lf 16845373544) (lf 64327135158341) (lf 64327135158341)) (lf 140204310421687)) (node (node (lf 7822230220957885309074) (lf 85771570872336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543157) (lf 1130517864806744072) (lf 4362543157) (lf 4362543157)) (node (lf 679963) (lf 9076536752677232869390) (lf 679963) (lf 679963)) (lf 3162383)) (node (node (lf 990895282651873420) (lf 8264916047727113371672) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 1130537656821645332) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 7674674287159932289060) (lf 1925349) (lf 1925349)) (lf 3457357))) (node (node (node (lf 9739988966106397196292) (lf 963849490866397200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 90673421238059478307651596) (lf 112162266251316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1062950677531951160) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1949932)) (node (node (lf 26939175837705) (lf 1008900880973979692) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593222676) (lf 9371954894725486215220) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002017000365523092) (lf 6125057697579801018376) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1007731)) (node (node (lf 819738705199775878) (lf 139647641436176) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 499755) (lf 747682759690207244) (lf 499755) (lf 499755)) (node (lf 1663131) (lf 747678905225494548) (lf 1663131) (lf 1663131)) (lf 3391789)) (node (node (lf 1368227) (lf 9371810764144247308312) (lf 1368227) (lf 1368227)) (node (lf 8657575993) (lf 1130537656955863062) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 936838891037130788) (lf 7315693637) (lf 7315693637)) (lf 3490135))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 88255274414894044026257412) (lf 8265096191712208519192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953567420) (lf 90170355744804) (lf 12953567420) (lf 12953567420)) (node (lf 15906676933) (lf 90168544264228) (lf 15906676933) (lf 15906676933))) (node (node (lf 9731907717) (lf 10939990040) (lf 9731907717) (lf 9731907717)) (node (lf 103915460010125) (lf 139650057355316) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 1130512371275055172) (lf 130306960629957) (lf 130306960629957)) (lf 7986913395)) (node (node (lf 3288473609) (lf 918833285130903604) (lf 3288473609) (lf 3288473609)) (node (lf 103916265447589) (lf 9371954895824997842998) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 9002749773083725561864) (lf 48934106488855) (lf 48934106488855)) (lf 2056427)) (node (node (lf 963870385950048390) (lf 8264925050528321617936) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516123) (lf 891797947766325260) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 1098959680723877908) (lf 8389402717) (lf 8389402717)) (lf 3359023))) (node (node (node (lf 1597579) (lf 3228009) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 7084324429206577840156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 11953940561512599404548) (lf 1130511269750145062) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 91268055892006) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 774708756574732316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91277957943850287122169870) (lf 123158993305676) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12322920488879407054862) (lf 108862053875782) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 139104664576181)) (node (node (lf 10134659219) (lf 1144019866924638272) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 9298113888429124780108) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348821) (lf 936823496263729160) (lf 53332287348821) (lf 53332287348821)) (lf 115457138711704186634616894)) (node (node (lf 84122774184073) (lf 9371954874934276915216) (lf 84122774184073) (lf 84122774184073)) (node (lf 1466523) (lf 137998239137806) (lf 1466523) (lf 1466523)) (node (lf 9298167940976408625308) (lf 1062931982679670806) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 3825508361) (lf 8265060165114212745244) (lf 3825508361) (lf 3825508361)) (node (lf 14564335815) (lf 107762541953072) (lf 14564335815) (lf 14564335815)) (node (lf 13429720636300764741676) (lf 118755846455344) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 6346382602072256233604) (lf 12080930868) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477613) (lf 7084360466799689891884) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 1062968269717995608) (lf 1728595) (lf 1728595)) (lf 13798700558169410289718)) (node (node (lf 86321931657349) (lf 5756068777307456864272) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925142) (lf 85221278351368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 9076861010750892507148) (lf 14564384921) (lf 14564384921)) (lf 3285391)) (node (node (lf 1286299) (lf 98966247473176) (lf 1286299) (lf 1286299)) (node (lf 8389107741) (lf 137998641790996) (lf 8389107741) (lf 8389107741)) (node (lf 8657838169) (lf 882795691481890852) (lf 8657838169) (lf 8657838169)) (lf 3293509))) (node (node (node (lf 11208302727) (lf 3211649) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 1053954476615417994) (lf 138005084799024) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523735087) (lf 1098992666878574672) (lf 8523735087) (lf 8523735087))) (node (node (lf 95667176464518) (lf 16912449603) (lf 95667176464518) (lf 95667176464518)) (node (lf 31339638579221) (lf 7896125293534955274286) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762974726248130400632900) (lf 1108015261108060268) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896633)) (node (node (lf 10256632912558071889926) (lf 9371648630159615164432) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 106115288719541) (lf 1062934733338279944) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810635) (lf 1098956382188994574) (lf 1810635) (lf 1810635)) (lf 3375389)) (node (node (lf 4362313745) (lf 9297942723055982067736) (lf 4362313745) (lf 4362313745)) (node (lf 8523341879) (lf 82466593529878) (lf 8523341879) (lf 8523341879)) (node (lf 1892547) (lf 7674737337554715590692) (lf 1892547) (lf 1892547)) (lf 3457359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026919682631049378) (lf 9372080980121890029592) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 1130512369127571492) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 936839987327270950) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 810737553325326360) (lf 1138699) (lf 1138699)) (node (lf 1062952877763674276) (lf 117659958689846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707800064226900869260) (lf 1130522266879852612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16443662515)) (node (node (lf 79724190736521) (lf 1135006073083625524) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702591025301) (lf 9371864829330008408128) (lf 134702591025301) (lf 134702591025301)) (node (lf 103366625961301253300994070) (lf 7969741112153366380552) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 114852675792889672658419772)) (node (node (lf 48929945346069) (lf 9371756716550672252944) (lf 48929945346069) (lf 48929945346069)) (node (lf 352283) (lf 137998105378828) (lf 352283) (lf 352283)) (node (lf 6241820701) (lf 1098959680724336660) (lf 6241820701) (lf 6241820701)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3342701) (lf 1089541) (lf 1089541)) (node (lf 3825524773) (lf 9371720694350722990108) (lf 3825524773) (lf 3825524773)) (node (lf 125908377247941) (lf 1130517866820010022) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266084) (lf 936849882931986480) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112709673787531) (lf 864776894858919964) (lf 112709673787531) (lf 112709673787531)) (node (lf 855780147877691534) (lf 123159530176596) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510223377) (lf 1130534361642156102) (lf 6510223377) (lf 6510223377)) (lf 16980549813)) (node (node (lf 7748434236364146507923) (lf 1135019264605519939) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 9372081014206750490710) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977364) (lf 9076861008551869251592) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 1148555360443678910)) (node (node (lf 119309428007063) (lf 6420169582758764707864) (lf 119309428007063) (lf 119309428007063)) (node (lf 2056347) (lf 1130511268139532302) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 8707836062781040951318) (lf 8523620447) (lf 8523620447)) (lf 3522875))) (node (node (node (lf 13221666949) (lf 3416479) (lf 13221666949) (lf 13221666949)) (node (lf 7046897713) (lf 9298167905236374257692) (lf 7046897713) (lf 7046897713)) (node (lf 14027366537) (lf 114359611818032) (lf 14027366537) (lf 14027366537)) (node (lf 139104127639725) (lf 135248521117744) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7527046286980775231620) (lf 12885426211) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1466419) (lf 9371810775139363586092) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 129752774836328) (lf 14295916691) (lf 14295916691)) (lf 17114783975)) (node (node (lf 117108257235077) (lf 7084234350616960499728) (lf 117108257235077) (lf 117108257235077)) (node (lf 1515577) (lf 882780298318929928) (lf 1515577) (lf 1515577)) (node (lf 14564368537) (lf 738668407435853838) (lf 14564368537) (lf 14564368537)) (lf 3482023)) (node (node (lf 1946329101) (lf 116558433779736) (lf 1946329101) (lf 1946329101)) (node (lf 16980123837) (lf 936833944576983060) (lf 16980123837) (lf 16980123837)) (node (lf 123709958095064) (lf 90166933192740) (lf 123709958095064) (lf 123709958095064)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 774698305241579536) (lf 13355835527) (lf 13355835527)) (node (lf 26941055082509) (lf 116559910174766) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 1130511270958104632) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1098997064925085784) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175854093) (lf 810742495423397932) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 9371954891426951331886) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 639585917098639368) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16510779576)) (node (node (lf 100615582834835) (lf 100065222246416) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953526455) (lf 1098963530357309448) (lf 12953526455) (lf 12953526455)) (node (lf 1827019) (lf 6125057704176870785044) (lf 1827019) (lf 1827019)) (lf 3490077)) (node (node (lf 6509764625) (lf 9297969744653746339864) (lf 6509764625) (lf 6509764625)) (node (lf 17114341567) (lf 1130511268676403222) (lf 17114341567) (lf 17114341567)) (node (lf 1925283) (lf 8781541981979301953572) (lf 1925283) (lf 1925283)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3473761) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 100066027552796) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 1062939682415673380) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1107976775717486630) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 954852741401444376) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763625100) (lf 112163071557696) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6376005703) (lf 1130533261996294212) (lf 6376005703) (lf 6376005703)) (lf 2007157)) (node (node (lf 79724123619464) (lf 1135007172595253302) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 9371900858127027437632) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 828737101985349640) (lf 135804116066455) (lf 135804116066455)) (lf 1139548161054703836)) (node (node (lf 48932092846103) (lf 8265006115321614434320) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 1130534357749841932) (lf 1548459) (lf 1548459)) (node (lf 16980386013) (lf 7305649325995941199894) (lf 16980386013) (lf 16980386013)) (lf 3506485))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 3288653833) (lf 9297969746852769595420) (lf 3288653833) (lf 3288653833)) (node (lf 5839052807) (lf 137999850209318) (lf 5839052807) (lf 5839052807)) (node (lf 15906726091) (lf 1098979471933243440) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 1008895937198424092) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664227982) (lf 138552827412566) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1712333) (lf 1130522267685158992) (lf 1712333) (lf 1712333)) (lf 139104664461525)) (node (node (lf 46732801155093) (lf 1008922875703066708) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1130481580922486792) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384981) (lf 6789140486433576091660) (lf 14564384981) (lf 14564384981)) (lf 70927023841377)) (node (node (lf 119309428007049) (lf 7526974227183351070744) (lf 119309428007049) (lf 119309428007049)) (node (lf 4362575917) (lf 1062934733740933134) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 7305658340891777351716) (lf 15101321431) (lf 15101321431)) (lf 3473729))) (node (node (node (lf 1543577607) (lf 3539325) (lf 1543577607) (lf 1543577607)) (node (lf 10920940896786848202788) (lf 100067101294636) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 972891882010476680) (lf 138003205521456) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16980484301) (lf 9076861034940148318264) (lf 16980484301) (lf 16980484301))) (node (node (lf 3154239499) (lf 13690830915) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 9298167914032467279916) (lf 12148170899) (lf 12148170899)) (node (lf 8929188018558074372242) (lf 134150821412968) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16577781943)) (node (node (lf 117110136348821) (lf 8264825971336519286800) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543159) (lf 891797947497889800) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 7969732108252646506510) (lf 778333) (lf 778333)) (lf 3211529)) (node (node (lf 846763051944411276) (lf 139648178307096) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 137998642249748) (lf 12684992669) (lf 12684992669)) (node (lf 942183) (lf 1107975676205858852) (lf 942183) (lf 942183)) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 918813493921603600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 90671650296583557193433100) (lf 139649654702126) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344237589254090412032012) (lf 1130522266074546232) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1144045712696983726)) (node (node (lf 5435957263) (lf 918841537910636588) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337380) (lf 8265006135112823734324) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8117540287063797563540) (lf 6789068426640514777096) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16376332472)) (node (node (lf 118209782161559) (lf 117657408552976) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416622745) (lf 698136016963354636) (lf 12416622745) (lf 12416622745)) (node (lf 2056403) (lf 738671709728833556) (lf 2056403) (lf 2056403)) (lf 3375401)) (node (node (lf 303139) (lf 7896071238244798824472) (lf 303139) (lf 303139)) (node (lf 1144019871287656622) (lf 85222218334230) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 7852597349) (lf 8781587017975575740452) (lf 7852597349) (lf 7852597349)) (lf 3539285)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (node (lf 127005338427527) (lf 117658213859356) (lf 127005338427527) (lf 127005338427527)) (node (lf 55531042086981) (lf 137999849750566) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 936839988938145830) (lf 6912794663) (lf 6912794663))) (node (node (lf 42333143965709) (lf 1134990677303123992) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449698375) (lf 1130538759554515012) (lf 7449698375) (lf 7449698375)) (lf 16980549875)) (node (node (lf 114358941237384) (lf 954868679756505152) (lf 114358941237384) (lf 114358941237384)) (node (lf 9002857885867424645268) (lf 9298167925027583557696) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 1098953083654111240) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9335178535360133824700)) (node (node (lf 48932092846101) (lf 8265060158517142978576) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1130493675953225742) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 6789149499130388987926) (lf 14832803997) (lf 14832803997)) (lf 3424567))) (node (node (node (lf 9463472261) (lf 3277175) (lf 9463472261) (lf 9463472261)) (node (lf 7046750217) (lf 7896071240443822080028) (lf 7046750217) (lf 7046750217)) (node (lf 1035945575395639430) (lf 1130534359494672422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 108860241657904) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 112711552868493) (lf 11543273516) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189365777) (lf 139654889193596) (lf 26941189365777) (lf 26941189365777)) (node (lf 1843409) (lf 1130537660848177232) (lf 1843409) (lf 1843409)) (lf 2023543)) (node (node (lf 99516071190675) (lf 1135024762163740739) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669463) (lf 1130485978969063432) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 936825693676109836) (lf 15101272279) (lf 15101272279)) (lf 1729453183866994784)) (node (node (lf 7969822186296669536392) (lf 9297861658262689251352) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074909) (lf 1130538755930636302) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 8781397866791225835556) (lf 1843297) (lf 1843297)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3441023) (lf 4764917767) (lf 4764917767)) (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 118761216049288) (lf 138004547862576) (lf 118761216049288) (lf 118761216049288)) (node (lf 139104127590573) (lf 9076861041537218084932) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 96216999387271) (lf 15033720928) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 8264961095818015064110) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 1071986464089030764) (lf 64327403610181) (lf 64327403610181)) (lf 140204310323415)) (node (node (lf 7822230218758660702340) (lf 6346382602065745772560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 972852292208517128) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 747675606690611214) (lf 614427) (lf 614427)) (lf 3195157)) (node (node (lf 8117414155484147122316) (lf 9297933715856727310360) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592311) (lf 738675561106538518) (lf 4362592311) (lf 4362592311)) (node (lf 1990885) (lf 828752498369429540) (lf 1990885) (lf 1990885)) (lf 3490125))) (node (node (node (lf 84122371432583) (lf 1008885487811190800) (lf 84122371432583) (lf 84122371432583)) (node (lf 90673421238057828838834188) (lf 116560312827956) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114897932) (lf 1130533261190987832) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15973843152)) (node (node (lf 44531361882121) (lf 1144008874291871788) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 8265006136212335362102) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834291348) (lf 738665108900970504) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1007723)) (node (node (lf 963853893275631750) (lf 7084324422609508073488) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 499739) (lf 1130494775330652172) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 9002758786880050085908) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3440941)) (node (node (lf 1400995) (lf 7822338305145354944536) (lf 1400995) (lf 1400995)) (node (lf 96718788228421268288241712) (lf 1130538756467507222) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693605) (lf 972867686445547556) (lf 7315693605) (lf 7315693605)) (lf 3178841))))) (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (node (lf 99517413499013) (lf 9298122867041077215256) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567416) (lf 137999715532836) (lf 12953567416) (lf 12953567416)) (node (lf 15906676901) (lf 9076861023945032040484) (lf 15906676901) (lf 15906676901))) (node (node (lf 10268778629) (lf 10201096216) (lf 10268778629) (lf 10268778629)) (node (lf 130303739076749) (lf 105565330604086) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 936856485035114564) (lf 130305886822541) (lf 130305886822541)) (lf 7986896979)) (node (node (lf 5435957257) (lf 963869282075697204) (lf 5435957257) (lf 5435957257)) (node (lf 103916265447573) (lf 7822338327135587500096) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 738665114269679624) (lf 65426915254295) (lf 65426915254295)) (lf 2072701)) (node (node (lf 1253401) (lf 7822230214356251344912) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1130512367516958732) (lf 417835) (lf 417835)) (node (lf 6510321693) (lf 81372450783252) (lf 6510321693) (lf 6510321693)) (lf 3408175))) (node (node (node (lf 1335443) (lf 3260777) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 7527046286976412385308) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 11953940565910645915652) (lf 891803996086911014) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 9076861025044543668262) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 783715955829489692) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 138552156323916) (lf 131403384971431) (lf 131403384971431)) (node (lf 1712209) (lf 138001997692998) (lf 1712209) (lf 1712209)) (lf 134706483601589)) (node (node (lf 12013707411) (lf 954875276826345539) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 9371900864724097204300) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603545) (lf 972852293282758664) (lf 48934106603545) (lf 48934106603545)) (lf 115457138711704186097745982)) (node (node (lf 101715094462613) (lf 9372080975723843518480) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056371) (lf 828747553117241358) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 1098960780235505686) (lf 1826911) (lf 1826911)) (lf 3440955))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 7046897701) (lf 8265096193911231774748) (lf 7046897701) (lf 7046897701)) (node (lf 14027382921) (lf 138001863180336) (lf 14027382921) (lf 14027382921)) (node (lf 16980484331) (lf 130849266532400) (lf 16980484331) (lf 16980484331))) (node (node (lf 7526974222789667537028) (lf 12080144436) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288702993) (lf 8264952087519248678956) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1130533263338471512) (lf 5839167571) (lf 5839167571)) (lf 17114783987)) (node (node (lf 99516339658901) (lf 83572547584016) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076626847213796245654) (lf 137997836484616) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272277) (lf 6051198666989325418510) (lf 15101272277) (lf 15101272277)) (lf 3293443)) (node (node (lf 1269907) (lf 100065759117336) (lf 1269907) (lf 1269907)) (node (lf 12953559221) (lf 1130504671472320532) (lf 12953559221) (lf 12953559221)) (node (lf 8657838161) (lf 891802890870849572) (lf 8657838161) (lf 8657838161)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 9663963152) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131685) (lf 100067235512366) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 135250333057072) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 118755846586456) (lf 17114718443) (lf 17114718443))) (node (node (lf 95667109314694) (lf 17046683715) (lf 95667109314694) (lf 95667109314694)) (node (lf 29140480991253) (lf 8265060175009817395246) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 1130538762238869612) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577667257)) (node (node (lf 10256777027746147745798) (lf 94567664025616) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 101717107974297) (lf 1130533257969762312) (lf 101717107974297) (lf 101717107974297)) (node (lf 2056413) (lf 7969930266636251168782) (lf 2056413) (lf 2056413)) (lf 3391773)) (node (node (lf 6509797393) (lf 9371729699350954491928) (lf 6509797393) (lf 6509797393)) (node (lf 8523341871) (lf 85222217875478) (lf 8523341871) (lf 8523341871)) (node (lf 1892515) (lf 7969885242734605287460) (lf 1892515) (lf 1892515)) (lf 3539279)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 94568469331996) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 972867689868099620) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 972868784883105830) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 864780748853870616) (lf 1006739467) (lf 1006739467)) (node (lf 1062944631225090188) (lf 123157516910646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 107762542248004) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577880243)) (node (node (lf 114908697059469) (lf 1144013269854871604) (lf 114908697059469) (lf 114908697059469)) (node (lf 103915996881045) (lf 7896161332227578953792) (lf 103915996881045) (lf 103915996881045)) (node (lf 103367511432038939215151126) (lf 747672311913824264) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 114852675792889672658288700)) (node (node (lf 1677910025) (lf 8264961079325340647440) (lf 1677910025) (lf 1677910025)) (node (lf 94905178124558540946620442) (lf 1062934733606715404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8389369933) (lf 9076861015148939018260) (lf 8389369933) (lf 8389369933)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3285391) (lf 872488965) (lf 872488965)) (node (lf 2617548809) (lf 7084333436405832597532) (lf 2617548809) (lf 2617548809)) (node (lf 8412670172895966150788) (lf 972868784883023899) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976939) (lf 972878680487821360) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049483) (lf 954870333855924252) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664260774) (lf 138552693194836) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750395921) (lf 1130537660177088582) (lf 53331750395921) (lf 53331750395921)) (lf 16443547861)) (node (node (lf 1220629) (lf 1144026463994478659) (lf 1220629) (lf 1220629)) (node (lf 93696104703966975552176150) (lf 9372081019704308629600) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549287205854937112) (lf 666609713886167052) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 1148555360443547838)) (node (node (lf 101715094446217) (lf 6641530511643681980440) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150015983770) (lf 1130512367651176462) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778327) (lf 9076861016248450646038) (lf 778327) (lf 778327)) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3441021) (lf 13221798021) (lf 13221798021)) (node (lf 7046832137) (lf 9372080982320913285148) (lf 7046832137) (lf 7046832137)) (node (lf 14564237449) (lf 138002668585008) (lf 14564237449) (lf 14564237449)) (node (lf 16980484325) (lf 7305793459875714990136) (lf 16980484325) (lf 16980484325))) (node (node (lf 7527046286980976582788) (lf 12886237248) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3691421747) (lf 8265060173910305767468) (lf 3691421747) (lf 3691421747)) (node (lf 16309215443) (lf 138004547862632) (lf 16309215443) (lf 16309215443)) (lf 17114783959)) (node (node (lf 117110136316053) (lf 7526956208386795044880) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558581) (lf 882790748243132424) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843417) (lf 6789140487533087719438) (lf 1843417) (lf 1843417)) (lf 3514795)) (node (node (lf 85837127663780156267462668) (lf 117657945423896) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12685058221) (lf 1130517865612050452) (lf 12685058221) (lf 12685058221)) (node (lf 123709958062288) (lf 1062939679261065252) (lf 123709958062288) (lf 123709958062288)) (lf 3260743))) (node (node (node (lf 11208417415) (lf 810727102260609040) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416805) (lf 117659421818926) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162573) (lf 1130512370469748792) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718383) (lf 1108015258624950376) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140973577) (lf 864785697394393132) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864341) (lf 8264961099116549947444) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 7969633025762309292040) (lf 134704738771141) (lf 134704738771141)) (lf 135256306548920)) (node (node (lf 118207768879251) (lf 105562780467216) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 1130537656016338952) (lf 12416639129) (lf 12416639129)) (node (lf 2056415) (lf 738671705970737172) (lf 2056415) (lf 2056415)) (lf 3522845)) (node (node (lf 6510092313) (lf 9371756720948718764056) (lf 6510092313) (lf 6510092313)) (node (lf 12819292335) (lf 936831191234076694) (lf 12819292335) (lf 12819292335)) (node (lf 8929278100447367282850) (lf 9076689887159191650340) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (node (lf 3691372583) (lf 105563585773596) (lf 3691372583) (lf 3691372583)) (node (lf 1663171) (lf 1071946881670430756) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 91268055433254) (lf 7047274535) (lf 7047274535))) (node (node (lf 7453250302387237781643) (lf 954870333587488792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 7449747527) (lf 1071964473856475204) (lf 7449747527) (lf 7449747527)) (lf 68727329169461)) (node (node (lf 936828446616682632) (lf 1144014371850010678) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 8265105220901695832128) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 936823494652854280) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804)) (node (node (lf 1677893641) (lf 9298023783451228373008) (lf 1677893641) (lf 1677893641)) (node (lf 1548443) (lf 698139315632504846) (lf 1548443) (lf 1548443)) (node (lf 15101304989) (lf 7674584207470803320854) (lf 15101304989) (lf 15101304989)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3309941) (lf 4630618117) (lf 4630618117)) (node (lf 7046832167) (lf 9371756723147742019612) (lf 7046832167) (lf 7046832167)) (node (lf 12027736550504384708614) (lf 1062940781927301158) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 1107986671322202160) (lf 15906726059) (lf 15906726059))) (node (node (lf 112709673787525) (lf 1134996726765027356) (lf 112709673787525) (lf 112709673787525)) (node (lf 8781505959233624260750) (lf 139652339056726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027432081) (lf 114359612014672) (lf 14027432081) (lf 14027432081)) (lf 139104664461493)) (node (node (lf 46732801187861) (lf 1008922871206674499) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 698139315229851656) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 7305649320498383061004) (lf 14564384981) (lf 14564384981)) (lf 70927023841345)) (node (node (lf 828746454143238280) (lf 7822122132363240767512) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575901) (lf 1130533258372415502) (lf 4362575901) (lf 4362575901)) (node (lf 17114603743) (lf 7674593222366639472676) (lf 17114603743) (lf 17114603743)) (lf 3506497))) (node (node (node (lf 2617319431) (lf 3359103) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 105564659515436) (lf 3154485291) (lf 3154485291)) (node (lf 114362498449544) (lf 10402725936) (lf 114362498449544) (lf 114362498449544)) (node (lf 16980484269) (lf 7969885260326791331908) (lf 16980484269) (lf 16980484269))) (node (node (lf 3154239495) (lf 13691805772) (lf 3154239495) (lf 3154239495)) (node (lf 16308936883) (lf 9371954890327439704108) (lf 16308936883) (lf 16308936883)) (node (lf 1744981) (lf 138005084799080) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 6641530511650192507012) (lf 9297843639466133225488) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737953558553) (lf 1130512367248523272) (lf 35737953558553) (lf 35737953558553)) (node (lf 761931) (lf 738668411193950222) (lf 761931) (lf 761931)) (lf 3326217)) (node (node (lf 990878240020267148) (lf 6420241640352802766872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 16980091053) (lf 1062934734143586324) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 90168543805476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391821))) (node (node (node (lf 1122313) (lf 918841536031588368) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651620) (lf 100067638165556) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827885064449117683724) (lf 101165472481336) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16040960209)) (node (node (lf 44533509398543) (lf 954857684640227372) (lf 44533509398543) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 8265096207105371308084) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002018649834406036) (lf 7969660047360073564168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1024123)) (node (node (lf 118209782145171) (lf 123154966773776) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526425) (lf 1130481581190922252) (lf 12953526425) (lf 12953526425)) (node (lf 1728667) (lf 9002749779680795328532) (lf 1728667) (lf 1728667)) (lf 3424553)) (node (node (lf 319523) (lf 8265006119719660945432) (lf 319523) (lf 319523)) (node (lf 1581121) (lf 137998776467478) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 9002947946860493013028) (lf 7047258181) (lf 7047258181)) (lf 3359063)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (node (lf 127005875298439) (lf 123155772080156) (lf 127005875298439) (lf 127005875298439)) (node (lf 46734412128261) (lf 828753601303609382) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 936839990548758566) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 10940022812) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026184060943) (lf 139650862661696) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449665551) (lf 107760730013723) (lf 7449665551) (lf 7449665551)) (lf 16443662549)) (node (node (lf 114358941221000) (lf 963875879145463872) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499191) (lf 9371954901322555981888) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 74775381016584) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2089087)) (node (node (lf 3825410057) (lf 8265096187314162008080) (lf 3825410057) (lf 3825410057)) (node (lf 1564827) (lf 747682759824424974) (lf 1564827) (lf 1564827)) (node (lf 16980353229) (lf 747680010105831446) (lf 16980353229) (lf 16980353229)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 3309943) (lf 10000343173) (lf 10000343173)) (node (lf 3825606693) (lf 8265006121918684200988) (lf 3825606693) (lf 3825606693)) (node (lf 14027382981) (lf 1130537658029604902) (lf 14027382981) (lf 14027382981)) (node (lf 1941613) (lf 114356189265968) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 13087637548) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 7084333445201925619756) (lf 4362477615) (lf 4362477615)) (node (lf 15101206673) (lf 1130538760359821392) (lf 15101206673) (lf 15101206673)) (lf 65428660084791)) (node (node (lf 117108257235091) (lf 1144031961552699459) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 738675560167014408) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709622509721) (lf 972854491231944716) (lf 123709622509721) (lf 123709622509721)) (lf 3195139)) (node (node (lf 972878684850667656) (lf 9371648634557661675544) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 8389107765) (lf 738675560972320788) (lf 8389107765) (lf 8389107765)) (node (lf 6510338137) (lf 9002758795676143108132) (lf 6510338137) (lf 6510338137)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 3473791) (lf 4765048839) (lf 4765048839)) (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 130852286480432) (lf 630859) (lf 630859)) (node (lf 139104127393965) (lf 9076861042636729712710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783705509597364358) (lf 15033172035) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 8265006131814288850990) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 1130534364192292972) (lf 48933972254741) (lf 48933972254741)) (lf 140204310323383)) (node (node (lf 7822230220957885309060) (lf 7084252365015470014480) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825639449) (lf 972862740790706184) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608356753915930) (lf 6789149494732342476814) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162391)) (node (node (lf 1946361873) (lf 9371720692151699734552) (lf 1946361873) (lf 1946361873)) (node (lf 4362592303) (lf 747680004065943574) (lf 4362592303) (lf 4362592303)) (node (lf 1876163) (lf 7305793448880598712356) (lf 1876163) (lf 1876163)) (lf 3539277))) (node (node (node (lf 9731907719) (lf 1134986279256612880) (lf 9731907719) (lf 9731907719)) (node (lf 90673421238059478307602444) (lf 117659824472116) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871749) (lf 1130537659237564472) (lf 130305886871749) (lf 130305886871749)) (lf 15973843152)) (node (node (lf 3288473613) (lf 1144008871808360492) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740181) (lf 9371810780636921724982) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 7674584199774221926408) (lf 1761367) (lf 1761367)) (lf 2072827)) (node (node (lf 963870386017198226) (lf 7527046280379342618640) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 1007677) (lf 85221546786828) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 747678910594203668) (lf 1810525) (lf 1810525)) (lf 3457325)) (node (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 747687708499165220) (lf 106115624304824) (lf 106115624304824)) (node (lf 7852564549) (lf 8781623046772594769956) (lf 7852564549) (lf 7852564549)) (lf 3211609))))))
set_option maxRecDepth 524288 in
private def p25879 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37dc3428509108e0d223e2cf3f0f8935ce7bd8d731be6379430a8cff00ca3d2c6fc8f7d1be2140c7a387d10f9e203c4178829107e1d847c0831f06723dac6cb4f8199fe01947a58df903f637cc11386231bea37ec361c7210c5a174c3614f7d9ef6379467f80651e9637e46f98615081a3dfc6cb8f7d06913dfe67f81b51be61854206833902fe13fc21b8f7d8fa2203c41486e91bee3b362fa862c867f07ec19f8ecc9ef7376c6f9824d1b911cfe39f87ca9ef307ec19d862704453a2e2d08e8a9e9707ec7a54f7790261fb642687ec9e73102c2fb8f389edb10347b64f7580e63b0a213c40b084d33fe67f8dc89ee707ec7b94f6d8a0a10da67fcf6d19fd3dce19c8eb69ee301b47624f4b8c4e3d2a7b7c31f044d3db61278df29ed7048c0c681689ed3166427b48458bfe138c34d475b908a1d6a7b3c25f05591e8e42c87a3071d211e19388469ecb0fb42024f63889e37827b0c1fb1d6d3d7e36b834689fb00fc04544f989f2158c27e4f539ea637ea7aec3c905153d6e1198dc89eb31b5c28e4f578b3a075a7a7c03909be048c21381690f7a1d7e422875e908f1f447a786c485ff0c1c17f83ae8f7f1efc26f88470ffe14ca7aac5e50bce00aa7a9c5c50a613d4636385ee903b211c40e85d69e9f203c41f4f4d83f6089a3a4c7490f8920e642288388eab1d5403d4f4b8676089a019c40b0066109a769c1a71da53d2613083ae8eab1d543df4f47881a186c28184369e8b0d247a1c7d11e7f3cfc3164f418bd219d279fc80f10513cf669e88208a3f102c2ff84dd084d147628e856b0a3d3cee264851a9e73137c2134167881a10dc0b3831d0f9d0d2630d8509086d0d1e1a3839b06913c4e01e810d1e253cde02d81669e6b004c007817a863b20bc3b04319863a0e4c18c4eb780e63ada799c1490b3a13da0c1c5670ac20fc4397417f8306006c0bf4f318da23b72797c1f9008e082a796c12502ad3cae25e854f0b9d3a2e01080b11d153ca637b858f013e11f4321827b1e4f21443bfc8310efd1e0e3dd87829e4b095c15242138c1a084a791c9c9138a0d3c4e34f21824a05f278fc7d7109a1f8a78ec9c303da29c2741c2a50df23a0a78dc12502b9176e2ec85db0cea19f2789c09101913c460a18f108ba31d0478945cf8ba215842e747ad871e1eec3d64f19865a3c5e42e879d90861e7278ac4130c1210bc2ce84f11ce93c4e4e881df143d3c462ce8e749e1f3c3c78881f113913c464e88f0f83da07ac54d41db838a076a38dc71b03e207b40f389b29e1b3c340f581e513513c364e481df142d3c2e04880c69e1307240e280c68997132c3494f078f9620ce42388329e0b02440704f0383fa096c0154f0187d60ffa77fc01d0bdd3bf6206805f086d20d641788349df70b4c1d74ef983f6188c2f74ef78c4601941124755908e1d523e4c7c9108a1d4a77ac4e51de7213c3f7c8430fdd3bc61ef83fc9ddf0ee4386470b8b0a1c2a212c40b084934f642287c88e1b1bdc386410781f2041c0828d3c8e171bdc3854eed97a6065c0c48b6100c62fd2775c40b0bee10924dbc1cd136d1ae635c87189dd304940ac40cf88be160c23a40cb819600440674ee78b3210a42454ee58e0216e4370872e8d6b12d434146a38d6a1a8c2f7447d8786190c388447788ee155c23e4ee38dfe166c355871c8e8307b40f389a88e371c6c4dd81e513ed1c6e0ef81eb147d057e2cf871a82b7056c009815e881307e4020860b06160842203c4090722101a39fc00d0e821cfa31cc63908c910f6038843c9d9f1c04363872f0ad61a4a004c8571021000600480011d9d10f620a85150c4a10f2770c1fb0672089a76fc36f0de53b761f8872c9db70b6c1d74ed98d661bc276bc2d306853b56026815c8e8b1d14400852e9da704940c047338e021cca3d0c82f0f413b4620981f9009e00aa41bc605090a10ba3aec8470eb91d263a4883697732eec5dc857c8ee7049c1d7474b8e961dca04bc1c9012d3b3e2978ead084d3a1e41788008fcb3a1c3f24ecd8c4e089a765c12502f53b261ea81d88fc31f8442c881082a7054c0a1802a829b04fc0a6802a83b316740ec4ec78b3213d2762c41508793b0e20a862908793ace0e28eb2845307ec31482289d830f2c2024ebf8f821d6641d87589d7b0f342024eb1838a3ac23cbc8590fc11d463a887969d771bfc38d4eb9908e1efa75bc629044d1fde42c87f68e9b1d343f2477b909a1dea75ac7f710b221223fdc8190ff51e7e3fd88190f3d3a9e0e28ea69d671684758c3cb03b53abe2978ead8f7e211c3ff4e778b4239da755c79110861da2753c5a31d4d1cb6380872c9d5307240704ea787b2076a752c7911086213a751c259055d3a8604c863f1d313a7e1e483fe9cf70dc473d4e9d8182076a74dc1fd03fe0eba74cc2590521039637b80e48ecf21343b34e979d1e0ff274ac7b30f1f21343c7450f898e143a749c2d31d2309641e783ae9d1f212c3d94e8d87a2051c73a4e8b83b6075c1e8815c81cb164c38740e381c600640724e8990c60ff43dcc7510f711e2e3a8878a9d073a0c3934e879062217a742c171037d3a0e42f878990621e223c2c8590f093a06092802a9cff132427b484b909a212a42bc85910ad39f61c983429cf70f1c1ff4e79879e0a3273bc1c501860f540ed474f8e9e1db20ecc1c50292076273ac1c503b1) (q (ReplayFast.packedGroup 6 0x20ee306820e9063059428287458e8a1f3a39fc123011e00d439f482f80c606a4045473f881a1cfc0b2481f8082082a3adc4991ad518e624c8e5e8c6f3b0c71344f1828e0f442d08e74892708dc725448d806e023c23688371d7e029a183c48d0aca124a14bc6590cf90a0e15588168007000c407816a83a317dc6f9416580ba3db2001c003107605ac6ee8d5302ca0a0c6a4805d052e355428284f1107e356c1a487cf063a207c5ce8b9b00ca188c1548f4d063e3dac6a3803f060e022c08d819103a205a4090815689e3000c4188d4e852f20ec0018ddd1aa60a0c6a4805d089e355c6a886150bee0a5c6a7883f1b910a5e00188308507000c41d80651aae0a0c001816b1bba207c6a942838c463d346a68339049a353a0b2c00302ca154c6aa416580060a0c6a480891bba354c0b585230b8614140b2428986d60ffa141c003011237746a9883b02d606ac19f8d551ab6170c28181658b9e268207bc2830c6e39f206cc77f0f49023616983128007376c001400b89e210ba001c8591bbe37a46de8df1181a302c0b585f701ee20ec032882f107e37bc309862d1046208475c875b0ebe20dc69b803d1086188c31c82a91e9a0a5c18f83391b2a016c06c808d0006002c775816508ce11ac0c48deb1ae20a240e880cc9087210c0b54e938c7639f604982629be305ac41d80651be1216673e883b02d63774032882f107e210c3118f4d067236540c88859139d39f641d816b1bba019442186231e9a0dbc4174de99bd211246fe4df1889237c26dec83b00ca36f26eec83b00ca3b0a6decec31b8d20ee41d8d4b1a9a08dc6ab483b9bb620ea6dac5fb011e00dc13880a71d7e109241dc16b107636d40338dbc907705ac41d80670936377476282370c4237426f3c2371bf9378e2d08db29bbf378c2248dde9bc7379c2218de29c07137c0c6852e9bff00e407a808f08da02926fdc3f1075d37e674387ce9b2f3d1c2818d969bef17cc7a14df38f8a20da6f8c49b1d8a18846ff4ded861a13ca6f2c8230c591efe3df88469bc318847624ddf889e377a6dec49b1d8a18846de4ddd89363b143108e02906f00dc41b4ddb893205aa6ecc5ff084d37263168d5b104234f41a44db79b96141c6ea4db3879639d26cbc7cf1d0e14c240cc8191bba36cc11b8dc29ab316840eb4cff89ea15cc24548598a0a141c6f7484d8fd21f02421c49b093237b2420c463012d20f66058c0d0af920be4178dd8907737a46da82371b8d100673e8400906f11b477546898dea1a2437948319a9a09346ab482f9b8e09346f4482b815200aa413c59703ad207e24c84971ab1206640c8dcd046636ea40cc23b049a36c240bc6230449203e07a810b1a9920360c68f4e82cf01740b3480b87863ca21a4c40d069111f637b847c8d731bfc35c40cf8952033a3ddc5a11d391c4e37b8712840b07d410241cf8386073a210c40b0841108e2058422886f103421b47298df21ca2392c6f90e491c8e37c87228e1f1bdc38747118dee1c42393c6f90e4d1dbe3dd876e8f5320643d447f39032205a3eec8190fe51ebe40c87dc8eaf1ebc3ab4747901e1d1a3e8c80f0fa11f6e41887da8f23210c3c8477790861dda3d3c84d0f4d1d0e42687428faf21343eb480390b2200a3ccc8590f312026417883c8fd320ec3f44631905618c22ebc81f0bad157e406855e900f201c2af48059012157a401c8030abd1ea6405855e8f4f20142af438f8f4e0e3a3d2c7a9071d1d0e3d2838e801b1d0c00647478e8e0032400c1c51ead084e0fc82128c7307ec77b44cb8e06132a20bc4170c71057e37f815e8ec70fac74f4761882620da096c1c702591a4e381869284c707f4131472b8e021caa397c7010e5d1cc63808730844b07ec112422383f6088a232c41708c907560e281d483af07140eb41dd838a0772108c1f9042108360fc820c841f07e4107422183f60882217c413085d18f6382863c8e331bfc38c47178dfe1c5a38ac6ff0e290b7e0ff82de89ab106426a420b83f2082a38ec6ff0e3903961e280e4867f01bc19f45d387e23b92114c073045106c61d1839d068505ae2e98de5036233fc0b5805f1b6e37cc6e4824d1bb60ce4031822783f6089c31186808ba737dc6db816b1ee63dea14ac5f70f8a211a0b5c16b1ef50a3e1478395052905ae2e98cff02d637c46cb805d089237922e9ccff02d637c422481b082d7365c0c88df31b2e05ac79f8cff00ba379441f8df90a0e184c2218de10bee18b4413882f10023d4a0b5cd970322365c67f8f3f107e37e428381fb03623adc18f8df30c2605ac3b08763105e1ebc41388410ba537d60338ec48d87157c1c786c31015211e01c8f388f570fbc749476d8eda0e3c361c8190f55174e67f883f1bf237ec67f806503f637cc361862d1bea174c3118f6f0d890aa603281fb1dee188c15382a9108d35ce19c817e907f01947a541b19bee33fc6db80651be637940d88df10c2a3dec7a58df90a063d1c3e8880f105220fc3168cff00ca3d2c6fc85d30d8a0c7c7c041b19ae606c46f24847844e0cce19983ae836333fc0d8803f1e8a36dc7ad8ddb108e365c03181250a821524769836902b93d167b18cff1be6185420680651ef63d2c7bf8df91e8a365a7b1ccff1be617dc7b140a5839a02926b9cd731e7f36dc6fbcdc9046e37ca423cdf30c2a103437386e91bf2) (ReplayFast.packedGroup 6 0xac615a839d05613fe60a488009f970f447e5447d8b0639bc23e4ff785723fd612b827a9fe7131c4014fed8cde3fb27f8c14909e93fbe0b981be9fdb0fcc3984feb8b2e3a327f4c1471fc93f9e05d8ea69fcb0f6473a4fe187b23f847534fe3858a3ef27f0c48302bd3f7e05d81d69fbb0fb473d4fdb8c4e088a7ecc09903a93f5e15c8fbc9017095c15e880a9fab1a5c17b412d827613440964fd387d630327e8c377080530361bb8c0c9f9f0f3475d4f8b9f16213a7e6c79105e93f2e0a381d48f17181c10742a5854a1e2c2524fc987d639ea7e3c3c11b1e1a5c3b788551f493f162c787109f87095c5ce426784ce0bca7e0c7a30ef209da7dfc37308053ef61dd82cf06a2080c1798f9b04fd3eee303820c9f731b443974fb78796389a7dac34d080d3ece17381ce9f6304bc0ea4faf81763aca7d6c3cd1f5719540af47dd9f360bea2adc2f70f1a1e543d187dd0ab613a27d4c3cd1ec93e9e2cd83cd1b793e96321858f0e253e8e1ec8eba9f43163c23e4f9f87b207627cec27b05ee3e6e3c8877c9f331a5c7a74f978cde3cc27cac3fd07020bda7c9c12f09cd3e4622f84789f1f15442e74f8d8cc61c9a7c5c7ef09d13e263a385d69f0f194c32585ee9f0b020c08f4f8387c21c927c0c35b1de13dfe25485c89efb0efc34b870e9edf02d47b74e7387ae39ca7bdc55109853dbe055802a891f15b4247446988d213927b6ce970e1d3dae1fe8e8f0e213d8e6b884729eb7117c2394f578b6e17327a9c2cf1e9f0efc6f4870e9e8b188c1114f3f8cde0fcc157806b05653cf642b87269e7313340964f37845e3842794c7f50ea20bea77bc0b903aa0a4414581451dd7181c1084ee587923d92770c147062d3b4e1e48dae9d8702e47534ebf8d2a0c5a75bc21706553abe05c81d48987130c2e74df18b2637c229fc5b50a7e173274fc45f09493a76035802a9d030ddc2034e7d80c2039a739c5951ce3195c75d4e6f90a639a63f985c89cc30c2472fc04b0421397632c80bd052139560388eca9c973c9c13b47a5859e085c3d287890545389e1f4836d0805381e1e68dae9be716cc22f8dde9be30b3c1df8697026e0bdc3ca87910e9e213c0e78713013237be31f82909bd719943934de99d4a0bda6efc7270fca12926eec1551ce9376e1b984069bb31ab438c4dc98fde13926dec6ab0e3136be1f584049b2b1b043924d8f8776162405087e7826e073a3c5c78b0fcd1fee3fd88609ae31ebc4294d6b8c1608326adc4650af9355e3ed84f3083611ca6aac0b903b5354e025820a9aa30db42034d4f841a082c2ec800f04490a261f482888f931f2421b4d4989be14cc74380390f8621626a3c19d09be00e475784269a8b01041074d3780d23a02696c12705bd18ee31d83ae99cf138c6ec428380d60a0a606c3cb07fd2e763d1877904f500c60188858936f011c1074953808e0462433c00f0421209634682de901b01bc77043118096182c18882108ebb1834027842e882f025420b463b8c76098a3adc1250612057231cc4790fb620120b4c16909fe3b1231bc2d30689124e3148224801b00346968e4b049e39ba246c7c900f5016e182805a801b12347308451001912360068e4b0892397c73782371c4e125c24c80651ce20a0c6b542a989d20a163f78806806b182c108400d99ce33943ad8e07008200d403384931c4e3d840068629044a1eac107860b0de200d400684931c4e0da47b0400d8926389c7258e6f006a111c73084431cba019c3ad8e07008200340748ce719ca082c132867d050635ac1268e5505520a142468d448927124c737431d8ac2146a09cc3cf1d31028e0b7812c806b397c3ad8e07008200347258ce719ca022401a831d1cc204440898d6b1a8a39bc04780a30416127c738824d046e395471383050551028e30a8e5d1a8a00dc3ad8e07008200340748e6904ca04e4108860b1ce6147c3de87c11a7a1d640b280a31b5e072c0e68f2d1b1d04e66a28e5d0eb6381c73483cf0c6e10241848e731b1e13e40ea84e3027118de31b8e4a863b397c01a84a708a504e60cd89b6806b113473080350c7235aa01ace6f0c2a1134730875b1c0e0104006860d041e08441e7841300fe03a4734810d1a8a0a44781831d0242170c4118821104a1d7469e87e902ca12c46d78467024a10bc6c784d70336073401a81388c73110c31c475b8eb6392a006c80d0019216626f8426901b392c3ad8e07008220bc4a9475b848639ba31bc24d1ca900360068e6e80b70a14105400d8eb6397c033800d09fe124c31b400d9c96219c3ad8e5f00ce36bc42c8d6b00b600346a2803d1cd2110c72e840b0bee022c7b0831f101a2e746c7475b90b200346a2803d1cd2392c737875b10cf08dc713475b9b5e14146b5805b1cde185421b87cb1d7201943ad8e61089a39744238d8f173a022a42cc00d1a8a209e0308f04801b00346b580611c96209c72f84471cde19f411b82831c4d209e7348daf00ba14147378615063a3cf421b431d9c9609341218e551c0e10247668e72801b36bc7348859173a363c0918035030e392c076808f00b602645ce8d8f039a219c434895b001a209c400831d12ee25cc2928f36973b392c0d789539caa093473748599c9603b46d78e6910b2397c28e85050322254a4d0c60d0421216604c8443088e3974730830708da25c2421c39d0521))) (q (q (ReplayFast.packedGroup 6 0x10540e381c9005612360fc848c814f015c0e381c917ce029c3ab84130bf200ac0fd8c1a8eaf148c0e385690aee07246228755178613d426f818d112e22540154755838e07142b4857702b237b40ab45f998ae071c0e48ed1091b08c460240a780ae315c5bf80a718360a7e118823d180a01045a240a7814e312431485230ae215dc7a580fd8a363b12053c02d17ce148c62b81c50ae215dc21886150a0a059402e85190f961f4c75c8757014e2d140c989b900f61164215809d13fd029e021803f188a211c5e1405798ae2dfc62980a700ae312430a80fd168a010c0208c45180a091c11884511882306c62681b5107e20dc14f8c670f7a2f9c69e805d0a1210da07ec02d0492094411e8059180a310460d804b1e962f0c63380fd030e06b45f380f9091a0d2207ec059005a03e414f8be70692062c2464057814e00b46298c5716fe03f45a2824900ae30140258bc281fb11246294057838e07241248251047a30146208c1b1da23dcc02b8c4517ce062c2228c4d106e03f43aa446f8bee17e4622804f1809081e103828a80af016402b80551892306c7b98be6814f071c0e486450056177c629846f18ae11445a2820d04a2092411e8c41180a306c05382108c8b191462b47c784a22d12237cc57038e0724237874b805619160fc81fb092330141188c1a88df31345bf857b0ad2104c622848b04e311b446b420d838e07247aa408381063122076c5e10cc1020e62684991745001e2378083000e31140218b45009e0296602824918ad001e0418b7f18b611bc2fd847101da09cc602804b178601045a2802d084a1f043e387590eae083407c807b000e0292106c04b178601040cb8b44840b182c10640ed8ad215ec20d849101062dfc62d839707520a443a54083810611bc0768b65008240bc60a40ed8106093c66640a786d23d32041c46f072e0ea4148857b0ad2020c102882d008600fc24880850c8a09c4238897f055603b40818b9720562f32047c08f01da029a416c46f010608142bd856911e6106c238849108de020c1cb83a90522289c1024645a05a1912155c1c5204d081659880410409020e643808308de20b41278bb1117e0aac560c235186520b6127882d191e013c4ecc241182120b607d84711b69020e041824f171615a42bd846f0752020c120824f105a12441cb829104e22762513c27114b127660e28c11191e012c238902717a520b60278c10810711bc041882d083623ce3178644905b020c5988271072e0ea4148857b0ad212445a7874b88e22962041c39707520a44237839f01060acc2bd85690086010424888f30e9604445c18a588e9707241d4839f0106038415946458c8a013c0218b3e8c8b2d3c0208c08853f0ce479a4083853e020c3228b3f049e3042322c083048218be1218b6081070a7c0418205a0622de206fc1c901bd020e2b4857b08de010c248839707520a4414f8b9311e6010c0418c0908e22b0414e8ad117fd020e0218243010611c46474083845617f401f862f005a07145608a270c8a0b04416897f0e96020c568820513b204c45e04b93982e090c668429f88de0e5c1d482910af6071c0e2856903923b440258491053e325c5c98bd908e209c4813c1cd144d0a7e2b4857b0392071c768849108de01041cb83a905220a7c5988c87849e2e2a14fc1c904e2321c2388ac115a2039c14f4ad1958215c41cf82250c4e1ccc3328ad0990f2d3c1278c8e977309045b248f391e640a45c748f384da09c460a429f91e60a7c14d8c3a91e715ec2b885690aee2e7c14e8bb8917f0724073446f872e0ea4148857b038e15a40e488bf18b62dfc6438c0508de1244209802b03f6306c1188c5688df301413981c7039223cc2378471189a3114209802b03f6306c226822f1689321e1cb83a9052223d60e381c911e922fe813839707520a440e381c9117e09bc13888f516f122fe1cb83a9052222fa47ac20f03f2177c01548f3838e072447988f500552e0e643846f08d62e0a643cb8908e2321a45fc1c7039222fc8195035a06a090c11b8bfea06b30441158c32a06722ec015502b82223aa2813c39707520a4481581c7039230dc813802b03f240ca813c39707520a448158c37204e40ce1158c1481bf044406f502b838e07240fd802b0bbe40ac817820f182940be1218ccca05715a42bd8413092240ac13788f5205e40c61218b8aa05f104c238902d8486323a815c5df082640ac13888f508e2083c604502b841e2de2814c26f16f1409e2ef820ea04b130475446b98b360f4c35c47458a061d147a3465183e24042106c30b0419192632486510bdd106620c84150a31408e302860309e540061ec85a320023aec34e86b6a0433a9c0228fe4a03f07a40f78944a03b16b437c81c30b0e1e9a80dc5831f211ade32786470bdd1a9635286b70bdd3a0e12b80d31d0540662d485ad16351c7675385a307b239d4022842f1e2a193c38e4e83857a0dee1f386651d0509fe2b9856d0a3509e613f837b04f1405e29c8ff0a02b16b454f501392de40460f38a16a01f22ac0f38870a01b16743559000a017162c34b87131de6402229ec53d09854026263852709d1401e06e811c9fcb168c7f25005876a0aec7fa50038b4640061ec87189d4b3a9417d4fff8bd21aea7fec4bb060d3e8e2d18fa29fd3168c7f44ffb87e60ad636785b90e5d) (ReplayFast.packedGroup 6 0x1d4c3abc75700d601cc3e4c75f17691d5e3a58b8f008e07e40e381c90056105465487570f6b12645da47578e962e3c0e48047038e07e4015841519520a0c24b8cdc8e9702643ab8bb50f921ed43a58b648fa7152422d47c9986e01ac01647c78482316a3dac757176a0264030800680f7071c0e4807a8eaf071c0e487b516ca1f1c61b8499195210540338ccd0f9200ac0fc87568f9301043ab47c78f6a2d9404c8065000d1ed604c8753005a01cc3afc49919511d5e1188c148ea730dc3a5c23d199903ee00780e6805f071407d81c5005d19160e381c9010a022401581c50c5f18bc455888303de22d2317c8cf03c22212249c073092511be3bf87b487f33d2c28d42ab976208dc5cf41cd97621d4c65b40fb92b607a44bb40f981f2306c1278c3281f308d411e8c5681d700b40758b3300d62d0407c8b4481d700b40758b55168a01cc5a0829b073e03441d482ad01f503ae0758b5f01a22cc45a280df072e07141cf811512b618bc0e68b3f166e19141ff8b4907f225ba07dc0d101be04544b440eb81a22d1406f802d022a03ac0378b4101f308dc5b040eb8a4610c42b8857716761464282897481bf00b406f8b7f01f203ac5a280611745037e08280ff01e62cc40308b74805f404c4ca402d805e03ec01682ab007e010406f802f04862de45df8397075200b4020828b005e03fc0e68085005e0e5c0e2839f12ba0b14202895e855700b401781c7039200ac2ef846f011621ac16582ab11a517e6282893288df130402b42ab841a0e5c1cf8e7b051208447a6903481bf00b4155816901bd0aae01780fb83f207ec81a40df80ae001c33b802d005e001c07d82ab07520e7c15980de8557015c815802c81bf334402b802d01be124c5d8849f194903ee6688c8f0752071c1cf85690aee072461982af053a40d411986070082084463b802b08120c2466a84fb17a6138c480405781f632dc016805701f61a04311802f000e3d34155860700820844126836918e10aae07d85f9005d03ee23780570d02198c01681fb02d208541558c83093203ea155c1c9038e015c0fd82ab005600bc34082830e96040c2bd8569005a05a4245846d023621da155c46f005e0aac02b802d0d020a0c020824317361264605446f805e0aac02b802d03f605a434082830e96071c0e484150056010401f846f106e1f043ac8243173637fc5df446f808211ba155c0570af615a401681fb02d2122c3408283005e1d2c1d481c7072e0724647846d0eae10540158041007e0a2c6088bd304da0aaa3abcbb10ea71264652474b971600bc02b868105062dd401681fb038e07243a580410056105424c8b848e97090c5bc45f9848605aa237cc8f04863022138c04111e9062e09a900a82d3071c0e48413008600aa07ec4991735015e02b9035005d015e02b81c9038e3b442bd8569091600b401780fd16f608dc5c540fd8392071c0fc804100563b441388c23046e323a03dc1f9008200aa02bcc2b005e08dc65b402d805e03f402b802d00f503ee64b8bab0506308a03dcb61038e07241208c111da2115a016c02f00ae03f45b080fb0392071c20a846f03f600ac0168629048230440258bd30bf22fd403d831f1ec101ee02a8123031601ec3a9875f02d117e67b985f88bd31a7438c45118d3a1a4a237c057005e2b045b040fd80ae2d84288802f0ae215dc2228235049611bc6198c770c523dcc07e451180ae14441d4839f194a17a481282b28c8b071c0e2804b061206cc0ab45f9849631da2f4c0570a2233440e4849f01ce2ec228fc369062d144633b800688df08d41258c331e9631da02bc02f049e015a084c5e90cc103ee08480fb1711015e02b8b5f0a2211142378b6916b2126c599811f1d5114462378b6916aa127c599902516aa2da424b8b5888df001c598846f169e015c5af85110cee2d62288c5f7106e3ae4411862d0c1e184c30a8b7116aa1444762446f805e071c0e4851e80af00bc0e381c900ae11bc5a7851f9da212361218b3e88df093c017405780ae00ba14fc059086d015e1278056814f071c0e2804b02b1015e12685f716622d2401b8243046e2cfc5a08057108e147c59b831116d9015e7a58b710c261f12018c6331df100be62b802f18821f1c62b802f188200c40fc80a68063315c02b802f16fe31040d181c7039200c4444802b0082029e1238c048063148c0e381c50ad215dc0e480870056104c2ef8c45048e30141088031178613d40e684df115d00c620a8c49082631142918571034a0c440a78be70832318c28284dd126500be02b8c5716fe071c0e281c9014e00c414f8c67005e2f9c2fc846f107e06bc60d8bc3039a1234015841511661414624446f80ae00c429181c7039211bc209841508b117e65bf8c57014e015c018829f18ce00bc29181c70ae2072420c846f8c8a00aa017c187038e06a419e8b45030a00bc07c84ff0a2a312430a80590f9201ea14fc52318ae071c2b8857703921af414f836f030a145c20a874a853f315c0e381c917ce1d2c0c38523082610546228c4908b201743a281af09be2f0a018c0a700ae315c14f8c1b1e96319c2fc8be70a0e00c40438b44806311bc0e381c904923014768804b188a2f0c0188ead1c0517e629181c70ae215dc19c81851ee6145a053c05718ae071c053817d02f60ce419e8c1b053e15dc29185710a2e)) (q (ReplayFast.packedGroup 6 0x3a6c12e85ee90ef08241474859809210ba422c45d1bea114a41ec065044120ee214882d8a9613e217ec2fd075d1b6e36d85ee904b027c402c4ab1f211d7e321875e8f93152c7f840c387aa030c14847c78efe401224fc3d1093d1eee2f787b504360d0a3dac6cb0daa17ba3afc09f04f51d5e13d84790eab1ebc3c0475387a239d23a5c259051919a6334866d0bdd1d260088e8a89071acc24143318b520cc20c5c3bf03151cfe1e68fd08dfb132480b465f8952406a322c5b31d0518c60f8901e8bf30f447704039807221622e5c6fd0c6111fe1f2847e85570f4c15541238b7a048a2bdc58b1ef915c601c8ce68a770f0c7d2451f87aa355224fc59d1bb9016e023805a869301741a44491838a1eea181c3cb03b10136181804c80171824005448d809e20ea109c04f042512160ed90210191120e16981550a3d11fe2d88d9488331b2c36a8648874b02e47e5439f81763fe21c5c3cf038a02e43d5856703b90dfe368834486d70f440ec43318a4a143a197c45f0b12157a155c6ad0e2d0a6e15782b301223a72143c39d0722196414842718d9e1bba106c5a103b5057e32f815e83ef0fcc337872c839b1b347a841ab88fe12142be41698c0600c20b3c33107020cba093c38b0712201207cc37f06fa2012026c1271049002e026800a81d7150437940a58cb2031a00fc01f1dfd00be0f489a8800f001c016c02f01f2029407e802d00e600bc05280fd005a03e403580eb049e2ec4652849f0932334433b8cb681d700bc07c80a501fa00b40358c491746127c24c8c5f0cee3132052c0a5049e2762017c02f01d62d145b0848d01fb011c07e40f5808a045a06fc6e90e31029e3a4884480f705d40dd4057834a022a017c05707520e7c0b3806100ca0ab4017807d00f631045d38c1f01e60a6c4b4407b82ce00bc03e8057074a0e7c0b4806506820184007839707fe06ac03d80df01ea03cc0538c4c80f725bc1aa896c805f059c033806500c2015c01781f700f6083424f8c3b0476334203dcc7700f631020d5cb9f04662e8a017c677005d03f63038287041d00be1cf8057072e0ffc2b88167038a3c342b4807f01fa00ba0b3c39f00ae0e5c1ff85710ad200b401e81670116044c07e82710c89059e016803d039a071c0e481670e7e00aa0b3c39f00ae0e5c1ff8167011221aa0b3c1c502cd05a61cf8057072e0ffc0e381c900c600b401e81cd055607ec19f8169005610541b581ab0112029c229436b882a018c0e385710aee05f428b853b04e3071446988a303d22382106cc270466312203dc24d046e307a02bc05704e201ec0fd81c7038a07240448087041a00ac7a6836b10d6059e46981e51145048e0e28651005d029e2418f0881070dbc7a6407b84e2020c20a807b0555020e13880831d520434016408384e2015c0d481b5035e061c041844d014e073401640a78af615c42b48577014e2f74608883d177e303c5ff81230a0a185c0b340a78aee15a427a85710a32029c20c8c3317c2309c5e08615024614140b344198e96106411885f917ea137c2828aaa8107071c0e484531da2020a138c08100af015c138806500c62f845f3823717e909c602b802d007a08340e682ab101a2f745f3824317e90736143827081fb153c2e5405780ae003c01e802c818b1ab418d4083818a020c07e84990e96309a07ecbb104622e7a062c5710af615a42bb816b01fa20f2053ccc1046230c2041cc2b046232da02bc0c509220314053808b00ae04341558161038e15c42bb81c903f63d2c01584150a42000c041824303991cfe0fd82aa89230194155d0350922315a062c0a70c0e0844062820e83ef0aac5d140c5850e0c24062802d00ca037c03f89471dda062411b8bc0818b00b403080670105029e053811300fe00b2053c44d02c215c42b4857701161144223805300c2019428c875509ea03143a98607041e0a1c0fb8c8f17a632940538cc083ef07dc30b823717462dfc6298c490e7e2f0a3a9c5770ad213d42b881610a3210642fc874b014e303c1188cc08e9732941188c0a8bf330241188c8e88332f4c1188bbe818b15dc2b484f50ae2058428c8c31184e308c5e080a78a0a137c0c68a02800f001c60a8ccd0486316a003c0a7001e011c00340a7999a07e43a98c93018a32ec0e385710ad215dc0e4874b16ca11442238cc519521d5c67084f309ba1d7c0538081034a00ac5fc84190bf11d7e0628cbb0e962d942288cc50eae1d4c6498447195218542fb81f9038e0e5c1d281c917ae00e442c87bd1a7a05945fc80630056177c108831703520da40bd4757818a32ec3a58b65088e32a42288cc50ea6324c2fb840918f60c445eb8d470476140c2828c3719ca0cfc5fc4753818a32ec2268b65199a1d2e1278c5a818b1d5c5da875f0f6a110c3ab87530e962e3c25383a9072e0a3408e80c48f6b1d4c25385690af612243ab874b171e1ed408e83a9072e07140e4803d051a03323dac4a70ad215ec2448753182a1d2c5c78f09007a1f1c5b2475798b61d4c60a874b171e129c1d48397051a03140868bb8818b15ec0e285690392032c062804909111d4e3a58b8f094e15ec0e385690392011c3ab8c370ea63b442448f0918b61ed4086823516c91ed63a58b8f0392011c0e3875303f200ac20a87c88ea71d4c65487b518b601845b28757046a30da3a9c06716ca) (ReplayFast.packedGroup 6 0x409615f82c514a1407e2d4850a92fb0b0415c897ca037167428f4cb78d3e32da172c59b05c9405e1f08aba9fe30ae47f850138ef609da805c29100963baa7f8c25705453f462468fbb1f9b3cbc1834fb98a9a05340e04fa59b86354c6c046a38b361a8c38c4f9b9dda1e6a7c8c17104320d1a7becf2f1aa607527afc6030dd93d561e58f649ea305240ee4d1798c62a3a37ec59d0df933ae2ce81da98c7318c4e8463b80420b6431d4921817e05140ea40ff820e33ac07f8d1683cb22d40f28920806b00d410886070e2d2e2665d8b889e9b0104045465d8cba293635487168d1f29340f28b1c85bf1a3c16f44a58b66034c25247e7843e0d1a2c6c3bd0b1a1f9a0dbc221107a01bc0db4f4b8386287a7a4cf9b04f13d0630186ba9e3316840a28f189d1f2a6c0f28a1e9d133a2423f4dff87720d3c2bd8d5f9d1e3bc206cc1c31abe03640e74c45847a385a386c3e518890bb63c782f285c704c46ff4269877609a417682e30e193cde6b58fbb0e2d3cd604c8ea69e670f347134f2787660bda78cc0c103ad3c5e1dc87109bd337a47684f0d8d921b4c7c34f09826a0bda672c79119c93bfe09a9008854b095c15e82a49ddb095c1dd8742818719640614ee18d2e2ab2252c66509493b461df87129d8f178c7a04ea9802200840ae457d8b7615f2751cfe5204205720afc3d702bd17a61eb85e89bbb1b3c6ee432d86a60cb274ec2cf1b4d1a4634884d105bd3a4632b8ca90e2d3a2e16d83429d070b3c17a4e7f8e6e2ae2269c4d30d2539ee34b858b026a3d3a622c5b1188937fe09a8a469beb151436b86f29b7b166c6de44a588be12ac2524ded807a031a6f5c1630f59377e16c83449bbb14dc79d4db5879210126d3cfcd071d196e2cf865a93431aac4d042b784360ada32dc65b1b4b1aa438a42eb87260d12172c6ab0e29036617582e501b209d26afc3bb1abd36563c8838e85cf0b9c13a440187d21b442004d5f8eca1dac3d1877f070e0b8c13a47ad87ca1b0478c847e8e1b1eb442a870c99cf0a2c3038ce69abb08641564d5585b634ae34f84ca99cf01041084ce584020bd2670c6d702ea3d7c2498bbe8ae7316c2b98ee699bb04dc7ea46af8d5e1bd266ac593026e3e62668c03f02ad26862a686ee809f013c4d04ccd8ed233163c882f299833304577835b15f933061a8835515e932ee009801b011532de35785ee99530a4414680470069329602380450625325e1da827699270ed413d4c8f85660abc0358f04990f006400780c899070f444db4c7b8aa611724dbc147136e3f2a63bc4771ae23e824f8c9f115fa0d644fb4c71878e3c02135c26b0e19319e20d847a95af1cdc56b4c6382c62aca62fc5350992316e2148ec698af07f40fd82ae98a73c9c3864c4d9e4e09f2624c55308b5311636087288f770b4c35886a10f7531063828f489877132429a8599085213ca61bc2b3055a188c7a64c3387a63762186c30d200530ae268857c982b1acc2ce8c14936f30ac4db831298630fc47dc4c2b8626182c18b42a587ce034c33285b30956117c1524c27878609ec7938712984704bc7f24c1582aa3052107c3150c0e083a60fc09f0c8609e22fcc5f9073639ea60dc7af08f1305e12b8274982b14dc73f4c118aa61bd2607c6631e61302e1e1853b1e4e1d7a604c2471c212ffe335872c97f315d42b384f497eb1dfc13a4be7838206dc2a28184861b0c347f24be18c4e1bb25e6cbcd1b9a3cdc68d4bcd979a08f41248db097bb16cc6ef4bd980c201941564bd785960b0456f4bd39a3e385c1178dd6979b33f41188d08978710bc3ae804905152f06125824f046a38624dcc4cf0d921a844dc4bbf8a8a14725dccd131a3e08dc695434185a60d025dacda70e123692052c0a505152ec61e78151017e07525d5c84910ae11fa5d3c03d01152d2e5d18b4b049a2d8a5d1cb471886094462c4b9f80c605ea5cdc3a305212e5e1d1828a82cf3c5c0b34b9389aa15f2180c301075d2e3e2a28b7a97170b4c36883429713018c0c04b859e8a3f6c3964b8380ca3d32479c3f311e5143e293850e96ff1e143cc82a30e420caa5bdcfdb04520884037851c96d30b4c5a287ab0e062da20b3c1630d82059a4f8c36106aa27c25bcc3b90e1d2dd6356900296e30f4c35682ab0c9e083a5b6c3d31f552da616987ab07de1c143dd48f38ce619c44794b658cae0aaa5b0c659051d0a4e1ce829296bf16cc6f54b5982e610ec28e4b5583fe24025a7c25907e619bc0fb88970c4e3a8a247c561091d2d26382825d075d2d161e782090d620c525a0c2171abd2cfe10486b106312cee29c84c91e652cde0e382d51d212cce7d08d7110492cc625a829695a31a140534ac180de08922d2c5a50af900a60a081510055007e1f882d312fe3cc436888f50de6174c333866b06860d142a9801f1df200a40be4a278ac20772412c58f0c862092501c3df14e127fe1e783a306020a2a4ecc21706aa382a4dcc2d70d25029e0538570841f0c5418b804b041d25fe16b86a11d9d25762a986f09267163c2c98a4492030b5401548f58d621bb2479c3cf1d223a6c16b85ee91af085c6ae46df857a095c1e1858f0c86027c3af87810f5e201236dc6df0db522fe422800f00863b1422d4897855e225c15948959cea22540ed48b387ba2a3a457c06b1e95225e0358f4c912b01140644883875e)))) (q (q (ReplayFast.packedGroup 6 0x13cc02083ab0742185482b8001193606040b28bfb0066044461f823718c900ce000803283031f2c75c803917b600cc009ce610612004c303848b1aa5000682b8615000a414c0008181053f0a7c610824d18390a7e11d8237188506060c08be3046e2fa20c0c041098220ba000c00520ae18540328181000205943e78809053e13742708c9d17921a1477e831f064a2e0c63685d91cc10a7e02084271061000600290570302019402083ab07420a7c0888bfd17da13740008427830e1086260808a8003140c0008744822301944178339022230dc41e429f800a148c82b86f103031854002883f067e06040b28beb049a2fa20c0c6151e850016002818118aa1144002824a830300148398cc2806731fc1268c64800b00cc002818119b211445b9824f18d1060637380338862330c30a8c8d198617dc2b385750982116420484f31992004c2108bd08027010418481af19760572002c43118ea00146618bf308b1001663a861b081a1ba422887c500262d8c5b785f70c5a208c4108eb91a7a15c41a48b39167a39840d9875b09ae0012009cc750f8a12f4260861b002639840d985f1030218b441188211d7234f4019834909ae1d6c1278be883030c246a981b30dd2186c35e84310ade0e842ba8cd70d0a109c2908bf7069214243e788090d8a36d48138c62802731d43e286e90c362d4466b8bd50bfe1a142b884e30f7a1f0c69e883506920a7c5fb84ff035a029c34c8cdb05c21c24667860720de084461a8013001e0ce40c04b518dd2186c2fb862d10463ae41278b510ae231925a8c24f17891f16648845116a2093c6234427835a15243ad44218f8a15c2002c5d90c0e20340028b6f047a30fa002c5f70d0a18b44118eb91066306c21384210d3200145b34c75a0e6330c62acc75049a315224ec49d100541ce228824aa0bb31b41268c4697e7010464685f70c36159c2ba840909e63324316882310423ae469e857106922f445f9830920b941be62c823508a22d8a245c3ab073241ba244c5790ace122c07e8488a0e3174408589768e37409c787897686831c6c1a08955132a07844b0506f82260a425ddc497177530966128237188d41b6637824d189541ae1d58399041608443038290a0d307e4306864110b137663208b431bb22d8a833cb431bb308dc5a34859986a08d462c481d99ae324466c8bd50d0a3762320c7050e06105442c40058c82001440e475b80961d6a60dc5f7006511862308c1b0b9541962388424a0c72c2c7478976a0c300bc4e88a9b03c2287a82fcc2d00be328282ec1a51e35416e382870303f2104c30685eea0b3185430b8c28a0af17dc2fa8c9aa0ab0f3438c50539e8605927c1c7391f0541461b98f00a09f0f2c0ea4efd8a06186c3624dd985de029a07ac03f01e923ce38088f28b2b0f4c2ca8dd88fff0fb4397452f906214142ea852f0d3620cc3ff461d8c3a3bf2826c35b07f917062e0816aa0971664279504980ca08927dcc011001e021c7dc4deb859e37aa823c65505c941161a783fc9f170fcc3964c579fa22e2e101816a96bf15ec34b8f8a90cf088c11085d910cd24ce1b48b8a8bf30dc42fc401f86d2007a3e4c59d0f911d260e287488cbb0f5c32e44d38b0a24ca241c3e716bd0ea61e8848285bb0b7426943978752001c31f839705211e961f187a48537315c14d4ef787aa3bda821c0691e410c6e1e8802916aa0c6a56dc3e515b53876121822b1c39228e45181e31111410651181e313a940fe4e381e3142940f60f78884a0770e441a25039950e11fc54f489f913e233a051c13d014540de2d685a9156d40ce304842ea06316b44bd4d2787ea0eba42cc6290bdd121e24388589a1b0cfc28b4bc19782390c68c82511c5d256e4ad8d27046e3432817c2bd159940b60a381c09ca7008400980c89a4707e46914ba38a96116a5a5cbcd05fa31645a385dd847a3072125c24b1745132e16b84ca84972d2c125824f18f108e62ee82389a4707f41464b078b06160458346a7a05e0b2c3534d0b8c0e1982051c4d10145266e2c18581133533a6816896697832f04125824d1a4d2f06690824f1ca52c4e2d18ea7012212124adc235049e38820a8c5850b022c4a085c5bd0ba2251c0f1895a820f0f440a8804903a903fe07f81070202042c67445dd9782177411b824d1a1517765e08d0f0466348a084c5dd0211027604e8a0e9c23297455a8643154502de05b802a85ab181c6a240a385aa028a076c5d901d91a9e4b382c5205d132e35384ca91070f3c4414dfd827a061244fc1e9113d37ee54a81e91431345615f8bcc805f00bc4e481e3142d00be0f7802e90b3181442c4d09a04a40ca182c09f0136286217ec30505f9340638082d31bf525360dc8309037d18c6318894d04620924686494d9a0208f46dc46319bfa349c1178e20868316f4318871b12be078c4a642398472382c70882511a1108e611c8d1b0476345211cc23d047238c2035c06900d60d02585c65112de07a44ad497da06225f255fc5850b062c2a480ce9b12020eba4bec97d157e0b1c4c05035a06e0b2c81a503792d20afc4b75035858229a2106c0bb041940ce53482b914ad40c68188a510586259a818c2bb059225a2817ca57058e25ba195c3dd065540b67d08978a057202c52b4eb787c63ada814c5850b06160459250278b7a3c3c4a381ef12dd) (q (ReplayFast.packedGroup 6 0x102414f400d801a1964671400d8bea18b432c8821195630e40068d3d00be3d1a047c6851e8e3c1c34d403980ae004c000860d091a159c2ba844f199e00e42048e6109ee19643ae403980ae000462c8311194e183420987050e0631e41198c351df200e202bc00100ae023c0539069194d029e0478057069207e4000860d0c82029c047c00100ae18340fc8dd916ad015e25387050002104c381860d00ae3be434040578002015c2188013094e12346678659011d029e07e804e80af000402780fd20cd004e253800120b618fc053805700262d5c053805716c62d1c08180a700ae000430684130e0a1c0c77c81b480af000482d8311049a188c14e8ca700ae312a14ec24d0002123431f83ab07320a4414e905b0c4612641d3424d8002123431f83ab07320a44177829d04990bbe18882ef19590c46221800085df18fc000848d07560e6414880010886126c5d7829d80c20434782424d89322eea0dac49716d5069676c804e814f18fc05384a70002416c0098077094e116a0cace6109ed03f603b83ab075a0e84125824f1695029e000863f0a921ad43ae408f8fa61d7201cc49719a5004e310867c8003004c253803900ee0004047862900e63b142a0845c811f00e41b18858807300e4000c0010026329c0538001190a17dc00984a7091203f40ca8b871896099401b846d106e1f0475c87591046023c5d78057050632b4308862c80af08dc614403983f2069401c805716ce181c3209066820708dc5a140578026129c03380570892040c66f862118ba08dc61c824d18fa06d44224103882a1c1438181f90c0e19042f7862118c208dc61e405783f2015c64a86070c82309202bc611002617dc31688231d7220dc0338041082a129c24481f900ae03f4303864107fd015e1cc85671722015c24d8bb68073069420a8013094e122438283ab0e060e842b3857503f2333c6488b6301fa181c5c686410bde31642368c350c42040c66982af053a260c2248439011208cc6618ae513c631e4293803909e62b8a0dac56f0aea3dcc1fc41a5802618fc053c4a70d05015e08680911e16022c015813b1ce9004e00081a50026015c1778ca680af004c0008ca7034a004c62c8077049608d40538c348027069418880128067018c02b40138002004c83684470495004e0098447168e029c0da4013806617cc0008b5700263ae4411862d0c26416441f8cb0862300041a481a50622029c1b1c24f0bb90c4603b824a80731c0c37f860b062200e2053c56f0aea18a47b080731ee60cec76284450a35004e0008c850ace15d42048caf0ae22f2c009845109e500ce0008033190a32ac3038c4b194e0d8c5ab804104220b841268c6f08120c2465780a717950d8e6538349849e312a019c1f90066333c303864118b230d411a82ef888e2d8a019c1f905de1904303844700650bbe0da8c1d047a111c5a341b5846e093c2238b42834b32e41778001194232e40d28cbd191217dc0da8c2d1ec23dcc18f833b17e232fc3428613189e18b441088390d8a141c65a8449049e2d6a0daccb9046e313a0d2c001194232e438186ff03f2182c1888641034a00e63748038834b30b411d8c72832b1c1437f8d0a82230bbc65c40a78bee15c40538eb90baa3792000c001034a044465c8195197a06d41fd42ef98e6093462741b581fa181c627824f049a08dc5ad8c73185a010441f8e6120d632fc1778bce832b313c127824d16b610246394111834a0654235846d0222333c07e8b8c82230d8c0d2819508da100c0da80fd022106d61b181a5032a11b41a4419586c606540da80fd171a12642018b76836b06541b180010862109462c8b8d09322ecc1418c35046a08cc5b181b518f110961b181950693100c24c8615176e0e9c5d28623049e093459a8ba9107e20345de8b991bee0d22201c00108620a0c1ff8403183a093c1268b43036a3082201c001086208f411b823b168e310c0dac061021a06d47a643ff970208dc5be4195832a0fee0008682832b069424c803706c6181c1b28c5919b6040c0ca8bb3050630d20cac1a5000212242b386ff0e0215d411a823316c631e42048e61032a335c27d8bd5084a138c3e08b27164a1fa439a84b0874f2ecc5d2823717410d8e0d2849706c6337c07e8b9519a60d9630a81d086c718fc000867c85df0b8456841a5834a32420dac1b508a506960008c89092e126464c8bad050630920cac5f70bfe335a0c0c03720c9044624c8b76800b131c14290088003001429184310002116201cc30b17f21aea019cb67049e3172000c00500020c442048033022200e45e3824d1789044600280010622102482e8032807300140008311081200cc30a82948067148c5fc8c9117aa137c63c8523073215bc1d0856719b6100c2e685c507f62c42000c041000a148c38183990ace1c041d3857509e600046488cd70bfe13740198c7902222fdc0c0831717aa2074108820b007206746a382ef0bb2181c3e18d4909fe1b8c24587a1063e261c0f883628303018c02083990ace06947a68ee90226076a088cc7909ba17fc2918431073215bc1d0857502c214140ca85190a5e0d6c1ff8b0e806717fc0098bd500721ef43e18d3d1d0e00cc5fb85051c0500ce02083ab07320e842b38111035220bc61a81130c3a12fc0ed906b09fe05fc1b290608003001429185750ace) (ReplayFast.packedGroup 6 0xf1c1e589e315a22b8c4528f2b1d02222e47c81e311152c966be8d85046e3632587cde71b712b960fd81f915c92b8e0fd8015004e07e47958e8102ae2b8c44c88b5040604c4572cd6f1ada08dc6ba4ae383f2080c30685c7098205aa306c1fb03f21832568c3cb078e22a47958e81130e24224f1c015003a3a04045402d83fa07fc1e48d23005a0eba4c3c1e31119227e44f88dc833f09041158d10833306640cd81a1034633d20ccc19f1a42066467b419f833e065c6c440a5879200540fe81f900460294691423384663bc2196c6c10659260e2dc8ddc896712cc2e748eb91d6222c09888a48e6319bc157432d859e0cb231ec6cd0d8e1adc172456d8c8e260c39885610ada3aec1ca863c93070e441ce8ebb0aca18f2499c6db1db92406337873280630acc01882ac91e712a44b840c790b2114a00cc019001e031a470c2d306ce0c5a469c6f70b161e9a451c6cd0ce63e2a444c2bb1de119362a8864c88d311a440148838eb215ea435c375037516de2db87fe846708cc3d8472f8c7e3f3a326c5971ead0c8619283211c290c8e6d483231b35021e04380810055011638c85610ad21cbc74d81cc8027024402280128bd30f5c2f4865d1d7619342f748598c6618842f7483f860e084c0b5472d9b7a0b941c983911d9e1cb433586b690731b4476f4835898e16a428646358c6a02542324013802634da418c0131f710c6e009831a9057004c441481d80262d5240cc01312011a8e00986a28053004c0144815802632da406c0131e191eee00987ba8fc3004c47947d380262da236dc0130db50a6e009829a839b004c0e6441980261062018c013006105a600981688f97004c7c34669802619a23dac0130f690536009814c8f8b004c80046b780261ada324c0130c911a9600986a482a7004c0a947c380263dba3e0c0131e0517be00985ee8057004c01547bd8b721b3c39547ab86d23b5a3d0c4c70edf162c5af475b841a41823acc23310911d2e02c8d968e8b06a452f47238002301a112c0650bb208920e4c24303911bd611b8001048630020e4c22b186901ae00983ef04b20b4c3d58b3703920e5c652802b00d63572378c1b514bd1a6e1018278816f004c05680b68c03004c059882a81eb004c07a802b0152055a283c0130c0e00c20facdfb154906d650781e914ad06a650781e3138100ee0fa860100763e2200bc1a90de5004e34d88e1002606d400b40138026141a2efcf931fc917763f787d88a1713a434a9002893b16c437c84c70b02172440888570fee1c94391850b070a12722eac3d70cae3b8a119c8570905084631f8fa2802f004c79585dd11c1004e740801307921a6c47085df002e101c2028373073a084411985d50bd702e414545e589821a02012c7351f41004e34d88e100263a044514013804a17942f585df0cc2004c33d45e59f5e3a0434d85d511c108fe40c85e5047e090c1158e188bcb17941168c088dc70fb439646c587960a2235ac3e70cca034c5ee469b897a004c34046278b16131c09a8b5e8027004c79588e08c3f0e64202461d848208ac1218d0e8bcb382c1188e30852f154414b40138026141c74085d5002706d42ee80130bd6179433a808f036a228a309cb751d45183e6d786748c1b375c305ce05046e37022ffc5490dd517ee42985231cd117ce06880990231141e28388d28be30e6c61b45dd911207bc46945d5911207b443544bf87aa12fa2b7c3ed1819004e0098507036a15ba2e6c7db102915be2b780128ae3026432f456f83de2222297c73b16f1141e0f8886a89b7136c40143ff87e60ffa270c7e10b91121626080890239004e4698e8111a60fb476088a2801b004c00642eb87e20db436882eb1c4d06561e383ed1f7d00968018fa30cae3eb42d183d9004a121420386e90329137605c811a897f02e474c44a78cae3e8a245c6551f4510562d183d91f463eac20a448987ae195c38b446b87ae39c2213c203058a370a212cfa3082b195c24244138cae3f3a201cd9505e50ffe33782b287f7195c3a543f987b207721d3c5a11fbd0dfe356836387a60c5a1a4c2d307e20dfa19acdd31b7e08d4682433386e2101a197c3b91ed90c461df8e970af50c2e04481c085df16ac254847c853f0fc4499429d8b5a3e0a004c0090b910a5e25e85ce852b1aec37a424d848608ac710424b8b2e1732119c8a311c106d620a84130aa6022422c41a5878e41420cac41508260606260845282270f1c20241118ede0cba081c613052903f619a8332814f044c5d3408f879636ba02bc057020a03cc67740579ac603bc68c40398bf60602009c243001a091c716400d9ca208fc71f4001801a00e40888013001a00e465a8001009e0b8482d860d091a159c2ba830b1cc232f427b8bcf0eba138465c85f5052e1884311861f1942417c0478cbe8073000402780390d66015a01cc001002600e43068e610ace15d427b8057896a1d7201cc001089a092a009c039001a0004009844f16b6093c627403988960002009c001001a112c65c400d8002015c22780390002416c009800d0c4e0a7a006c013001a06940004013801a015c000860d0ace15d42048194801b0004246860d08261c14381875d001a3be4598400d80021d742468b3100021d7402b844f002612340068659198d003600080570886416c30f875d0072004c307848d001a))) (q (q (ReplayFast.packedGroup 6 0x22b679584a911bd22ae2058411081a1f543ec87f70fde14340c4c18909cd17762058411081e177225cc4b91f1d227e4218db48db71b6c49148998822103c37c85b11005223e77288bc8bbb162423a85dd09cd21c6205840f0b1e3d8c7d048599116239a334c411081a19a2418c67f0d3a072240ac40b082215ec34b8ef4850b0a14273480d9d4e394c30946698cd21fe428648079f42190c3e9c8510fb611ea3e5c7f90fda139a3e4c9291fce22c23e2c08903711f0e370851c8f7702240de47b58d2a30ea396c2c50406094a36dc91910e63f9c45646b99b92201a126c24d161d0a0614080c88d6f2314509436385a60d8a352c25919511a8e1f1821705820a82334c40f08221e9a324c4290a9616640a487c919fe1334058808708b918f625a845c8c5f04ec19a461f87b22c4a30ec25f012d183e00e815702ba02bc675460d87aa076a300c2cf1f3117be0868ba6802b005431e45ed802a22ea2f4c0150e59004e00a80128bcf00544994087802a021a212c01510b1031e00a80c6883300542f4406b802a01aa19ac0150c0103d600a80f4816f005405b431b802a20c2137c015063508de00a86a2805300540144235802a2052117c015101907fe00a87ba83fb00543e941fb802a1b6a0e6c015039907e600a841883cb00543e541c9802a19a20cfc0150f69053600a814c82a700543e240c5802a1ada053c0150c9100b600a86a4805700540a94027802a1f0a011c0150bdd00760158015802a007401181e5033e00b443888ef014e0224062888f1206080c57281350262246c80688aa802b007401181e5033e00b443880a7002a009c04480c502ae06be806815c805b07ec0fc823f003a079479580a7005a06bc7f2819f113d00b600e81e51e5600b405380c503921092016c2c5005907261378f2b039207f444c41c98b8e07220fecf2b03ca067c0fe900d0c5d07f64848015004e057449a813511b9031600e8015004e07fc0fc8b75018907260fd81f91c7e05ac1188e0c814f029c00e81e5033e3cac35c40a783f207ec5e6801d03ca3cac01682c5003a07940cf81ff03f22d0c4818203014e08d411b8d02814f07ec0fc822f19f500b60cf88ef084a23e415f873911d2187c47e401d919e3a04467819f0792348c31f80070c1a17b42f38015003a00b4045860f0bc900b679588cf033e0f24691863f000e18342128daf1c4e029c01681fb03f218744608335042e33ea016c8cf005a101a053c915122e1cd4489402d919e0ddc467819f0792348c31f80070c1a07f42f685e703f600740fc8bcd0392029c0168b5491bb07ec0fc8d6f1af608c46c148cf9e56238c21246b991ba233a0acc4b7023d03161e986b902b203125aac6750d0107f60fe81f91eba067a5a8c20305f5237681e88dc91c7233c471873b11b92d2e1e8820c968f085c6cf4b4386ea2dc259ec3c31f42190c7254b3b8cc63cf259cc2171a952cd62c28e6f0af52cc642788550f221ee47ca4b27891a012c27c4ae38e72269a568cf611a19278e7a28fdb0e55261e34086330d05256e2a981c0921b185431649018d960b6c1a248eb8d561baa2afc58f08be157a464c64318ed2316510857b143522ee0e387c3072d0c1e0278306917304bc0e7400d801a05aa45bc66b1e611cb62a68f3106de1b44333866b102a1bba31ec63d0d561cb23ddc3690f7522d61d28ef6906b149441a464186a637aa019c03f006518d61f9890086930da41a44481890218d2139c1fb0c8109a6139826881b30f0406c48a987ca2dfa31dc1c70c751eee1f787ba914f0f1466e475f87861d7a3e9c3690fa50bf600082fc8ca31944747489b86de37d2200c36d080122363558b3a91170fb415a40c384b2030a0f2c3d703c9221605e8b608c1b07f40ff870107da0eba2f5c3d50bd510960fd860d014a385c1188e48814b08ac1218e248047029424580a507b2168c074802308491db61a782cf1e4d079632b8d22814b029479581e501d207c4807461f83f607f430f43fb87ae0fea052c0e900461cc4052819e8e633eb41e685a308262252016c3eb00591cbe33b82b08deb0dbc670461f87e61cc2297c2cf1cf50fe62c2852e864f16b439343238b460fe20cfcddb033d0c8630f832106463682190c3270642382a30fce37064236a20cfc19f07d60fa445d88c5119223040fd81f90572085c1018db08ad3080c15c8dd68843085c19442f18eda363a0cfc61f033d07260fd81f9039231646038231183907260fd81f90dea0724609419f83fa07fc0cf83cd075e15a43978006833f22140cf8e810c7e1a0c137c015003a10820cfc885080a101c1e583c7002a009c1378e8102ae3cac0fd81f9033e1ba45e6861d12b62b940cd88990b8a1832137c26f1d0223ac1788709121a22dc098889a85e307ec0fc88a7111a2f4c17888a884df00540138e811e56055c137888a9153341c11a8dc084df07ec0fc826f0e1224341018d6f1ada08d4679426f9af209bc6c348a7914e09bc0cb8d06914f065c68f4885800e3a6c4f18e8111090cd60fd81f9046a08be1278dba833f0cd40cf8e13045e3472442cf2b004e0f2c00a83c702ae222c4428909113222d4101813115c922160fd81f911522f3410182b90c1a22140fd81fd116e229c39a82af0cde22e2442c1e3110922a64c388a8914b080c6bb488b911622924f1c0071d36) (ReplayFast.packedGroup 6 0x21241c2c57b118d0ca62058411070a0df41c488c711a215ec34b8849109e1e643c887ef09d604bc0e081b9069a0dbc0b0831105ea232c115832889cf05a4443852b11b216743e58eb101320f2c24f88c7077e1cd42c2840b050a216c3eb884b019e1c3c3da88d4850b120c6d788c28313190c4384169914205a40cb818909ce0a1444387350b5a1614205840f10d207c4468830311b2223c46384f11f96235404c84af110113861ea8eae850b14ec1d385850e6a13840ea809901720a1440344e1874e0f2c1e884e1118e223c46c453b8e6a14ec46c888f110e051c463453b8292221a273c7cb03da21a4142cfaf0b0a102c2078285013202e446a88bd0c861f4c01242859f5e2354758859d0b5a236425488aa831306240b4819711420a1447285ad0df2221c0f688691f5e23542c184e70a7517362e685c88a773a9c04c8fe50816104420790031f46002c31f8c9f1161139e75380991fca04bc2e390030bba1aac46c42858312065c142892303de2272142c18902d2065c450828509161ce42d6840b081e17e427385830b92204c3eb853a8bf312a4273c1ef11250a160cb88a1050a246425484e7201a2472142c467031222440cb81ed0db506262fc88a103123f9474089228313062445085f902d2065c35c85ad0df2102c0978149028a1dbc491891d07b2400c142854509163c54645476f831217e435c88e511420ddc2ef46b99d02247a2fcc169032e22840c481f10bf224f443d8f9f0f9224c425484e68bf316b437c840b11ca21a47f28f9f1fce04bc46c871d050a150c64545df82a6151436986f289c316742c2901b03ae02644034169914206240b488e709c215547aa891e8aab222c46844e191ca3cac2aa88df0b0a1cec2ef88db081a103c3de86630b5612a427045df91b621a446a82b5072208322aacf2b03e2237a21fcfa10576357a0b4c43f1f4605a432a892e82d310fc0b4848b125105a61ec8dbd20063e8c2d181691f561c72273c5830816103c273853b9e6a11d2273c40b08221f643f785de82d31a74301840b081a1ef421281691cae386c72c80df0476393a21fc4671e56102c208840f1f46403480181530c7e1ae434a843f09ca1fc43ed8473095224ec1928942887f24c449c83258cd61ef20c4c8a1032e10fc46a8189087e15542738325095e3f9409781491d4e02642ee88d889cf0c9443a84a91fca04bc0a488791e6a1772192c8e511760c9427381970b52226443988750e7612a4205840f0b9211f4409886d0fae0f547ec847489cf0c9447288bb1e56102c207904f0132139c43e892b0a7612ac23a453b9e560c0c49b840b08221f643f784e50d2a1a5c2fc890a89cf0c9482780990606239445d840b081e16a446c84e710ea12a423a87d70ade204c43f85c889cf22ec46a904f0132102c208840f095e11d43ec87ef09ca1a5434b85f9118d0c96472812f0292051c437876f0a76026446c889f0b520f2c45d86f70816104420684e7050a1fac3f6837d07121fdc409901f106a0c9440a85c9095e2412192c40b1176104427387f50ea2171c14485dd122224141928fd4913f3cac49b892b09561772437cf2b11be05240a3889f025e22ec437887903e22472437c5a90816104427387ed1026230440a85c9095e21ba460c73b11a1227e795892b1232249c46089048a7723943b7853b11a91dbe0a381491e5621f443c886f111e15bc43f453b8796051c0a4812f11763cac20584110ede24dc48584e70d2e1fbc427853b1da223ec31f889e8edf052425785a911b222ac4624555887e0624795855506063e7c7fc876f117624b42c1894091773cac2c2858f12551dbe795876f11bd22c640187d508f51ffe0b6817106691dbe45d88e48aab062421f85550d72065c46c8fe51d4e04bc04c840b0822139c3f887db019e235235ccf2b116224dc2c4892a8aab3cac3b7857f0aaa15648148e8d0d7225023b7c8e50ffe3cac46f8147025e1dbc39d873511a223162b788e68fff236479588df0ffe239445d8fcb11a2231c460c73b111d22ee04c80b9100f102c20788d1117a235439d88068fff102c208840d081e36cc8278561013202e447288bd11aa190c23d87d50fb61fdc428901f004a1af43ff88e6916316042c189268d733cac49b86b9121510fe0c48f2b0b4210fc1cf8faf01763a3475383a711be04bc47288d10e761dbe20888d90ede231a21fc189091610fc1818197115b21a444cc1f111a110fe46c819711ca13c446385a9111e1ae42e3840b081a154c6598ca3087e322a447c58b10291ae637b840b0822103c2c586970d710a162058411081e160414241898312221a270c4e109410626450819703121f2c44785a90816103c44c8faf11b223542ce85831d62026445688819102172244cc1ed10d122062e6847490ff21fc39a8880911f23647d388e50e6a3d5447347cb83de2342334c02b1001065e79588de83133cac46f888f081610340c48669191632042248197169919a64478189081a19a40cbc58108161044206818f032e1f2c41a46698cd2328c2278b528cd311042218b5c831316042d886f90816104444c86690fd606221b1c36906c522ae2c0840b08223a9c82788e5025e1cd42738f770b91223e795840b081e237c45088e703da16a40f7858110d223447d788d5115622b423a847301323a9c4728643111d)) (q (ReplayFast.packedGroup 6 0x2a7443a8a7910fe3fec54f487f8b5a15143e584f304b21a5c2bd83bf1092213c42b879110e62a1c36b817507de0dbc03d834516b20806166820090e71f2c1ea83e5059e1c9435e8b59040239d40ea85630ac202bc28d82f982de0072100c3d5025e04ec17c801d040202bc14544f390e613cc43f84131dca2244449c97b0e6a25e2448c1ed1103275439a89d289e721cc6ed888112d2220473b8971095222044b58e77110221fc43984131dca22444b885830ebe101c1a6897312f2251c4b684c90b3a14dc16782171b662dec0978e231c3e3d3c0d086951a2611342794891a062251c2958b3512f1115621d8454911f05bc09d81ba90eb2ec443a487b8a8621ea443c7c1075d22060f688731cee222c43f89c313aa12944e5487f9d0221ca43dc01d010e3fba439d02710e621ec43f88798e761ce44bc887912f521fe439896e90f7409c3e5887510f521f62d584a9166921e63e5887890f7409c43983d503b2129c43d85b9186225bc4b9896912d625e44b690351bfd21ee4bd897312d225ac441897890e7409c3e5887510e6171473b81f1152a12bc1ea902703b2151453c8a9714d20f542538a9d0e6a1a5c54f87bd056a0e7407180d31ace35a433b8ca890e7409c3e5887310eb051c0518fcb015e00740b9886b8a8a21aa439c1f1204e21cc54f87cb10ea2a7443ccfe51d4e04ec057801d02e60a4e3678293177d21d60f88a7910e62a7c73b8a9507aa07c481381d9152e15ec424879714d216e425786cf0e56198c2d580d31d3d21ce73b81f1152a1294534487187ce13aa437c71f094e21b2306c0af012e1594306452f86a614ba436c86d0e762b8a436c9990e6a265a2e6c5cd0cbd03f607e80f903920aba434c4810af921660fd81f69077006c007815c902b073433586e28c73131431c46a587ae195c35284888adb19bc2b68fed0ac207dc36686c7100e03146d2480d8cba0732403c1cd1f151fde806880c8feb084432f42e78ef60ecc1ef825705ce3bb23ddc0bf003913361ec8b751b7a05720a1c4cd028500e601c84ec88573cac21587ba8fcb07946478e988f772acc3dd8a988f970f5449047bb83e225d23a3ca7f0d2e2aaa2fcc3771e01175e3a385d688573a042fc40518856014207cc7031db500ee07c803a8baf03e42eb474781f21d1a3b7c73709491d7e1e48e268ebb162c34b8ed08ddf0af412b875e8bf33cac2fc46e188a6189631288448db710a42a4863c8d73026420d8474894b12943f284828c131cd439d8b1a8bf32acc4ba81ed139d177616088d68b7f190c7d0854b9ae2197a275c665095237ca209c5a30825139e18684068823085c1aa82bf1c150a6642d82990e85103e1058d6b164d050e0a18c5a832f152c3dd40f981f2065c0f181e911a23a04443440d8da230c42b5840b03063cc43358667018a3694011440b85b614421c4c54513720aac3568375018a1b4c37740458dfe30cc15583d30d5a158c2b0864f0c8e01140e6839b0d261cac33580c4870b0dd43598c10865323ac327864706331b4c3648022860718fc17242858cce15b20c4c6e10c6903e679588df01f222820b4c4290c7903e60b4818909ce05a407c818911ca0a1421c815285271ef43108152850b3e8c205840d1d4e121c2e28e5a818302c4060801c831303e480688e481f305a414280f90312221c294885911b506263e5888681f30a142c286f702d2148c208840f0b7e171407c81891092200c14983f703e20c0c46a84f111b20ca4044886886070a4c0f88169050a03e446a839f10d10a4e0b4828501f20e2418188d0831306240a485850b8a07641d8870f0d2a03e441d88d4831303e42e288d509e20e1446c40f98b8617142df85850dee102c208840f08ce062407c863f0c121ae418c88030faa11d404c8ff91f961d7427585f90a4a15ec48388ed056a0f5414943198d7217142e186090312119c473876f0eba23642c285c506fa1c3c34a85230a4a15ec2ee814706311ae62df85c50b86161437b840b0822103c36d809908ea1f5435c88028db717142e186091f960e142fc46098b0a0624205840f10a21f6c23a80990c111ae62058c9e89d724e448784eb11fd18267e585850bf222f446384eb87aa3ec427545f99ff2236218cc375063113ae20584110d2e15ec77984ea8bbb241c2aac6cf0dd5041e304842f020e1aea1c4c3890aaa0e24291892f124a168478c8eb31b6602c409d808706ee3fbc00e4389871215bc49f852512710a160b4828511b617e435c85250e6a170c74086db03e223540c4876f0bba23dc3f5c0b90fa702243e4c4c1023d1dbe76488bc8db7247448c8ec9031223c235cc529110d192625a86488bf3236c29485f910d207c446884e70606221a2fcc0bb09ce3fe444340f98816104420784730fb6214407c87108bbb21ec292887889cf236c29288d88713247c292891c850b139c2c2828506063b247fc809911a2201c05d85dc850b139c0b488d90e6a148c1c48285028e028c2788fcb013217e41b881bb038205cc01e801d015e102c43488d5117a12bc46445f981463f2c04c84f1028e16144038375015e021c0e04285850a22b22eec1f110d10a161e58735118e15ec4248857050914ee0a380a31f960cd40b9807d03710e2629180891d020e240a380a31f9606e40b9833487131cd42d685850dee104420783291006) (ReplayFast.packedGroup 6 0x22ec14c462b8776080c6018dcb1ade1ba438b8dd30c7e0ba47e0461b91ce1cd447742998532080430d89d313aa1cd4476461b853208040f6897b12f2259c01287350eb10f9e12b82b90dee190c1f18217059e080c60c8fc0853300ec6ed861b05320f2c760839d117a3df444089c50ad2270214cc61b1102186c4ea803b1bb616f414c874504ae0ae44e288e913a50a661f386f9080e0db41a68ddb0792271c4d489c513a6085c0e183c5059e33544e6862b1c2e21c414c84828c3700ec203836d1bb6186c7608775873a22f443b42538e6a2a445418a61042e0b3c12b82b9040622a43ba82528c37078c5108a23142a284c39a82170a5e286c29b861b1c4606840cd81911a2635fc4638d9e91df26fc0f3895891db2704322894691d7095c15c88e984062cf2473c9bd03ce255a471c6430142152a46cc7db0cbd23263aa827a91833b041ce8ddb117913d62468d5309e922f61e580b90bd6402c82748bb8a821ca2444c657082d21de2608876910f080c6b7487f8c7e105a43bc41701da234204ec09f0139218632988768f830f143e048158c462b023e0c3bf14251d8e1e686ad05562d9408983730736083a394cfa70982105c2f2864f1d8e031c21288c1085d1a961f389c28d0f12b447146278f822322083c71d020d157e37b855e8c37221c5bd455589522362187c3250aa90c0618783008c27178440a45278a4e189a196c3e5065917be1eb887e8baf2d94352440b8d96102a2adc0610bdd0a2e3b1825907d60e5c1e4828a84d31bdc134449d8a4a1272196c163065901ae1e7806a8a43403430944eb87be0f8453a403b807613ac0f789ca807713b401d441f883e1ef224dc2a309360a82276c4a9152900b61e9802d0e3113ae254803a899b12a44f9441f864a199c2aa441d883e10742eb44618b0616044fe443f877e1bdc29581350d2e156a194c53706520b9220bc4c10d0500ee01d81ef005e409c4e589c307be105c4e9873b087e275424184eb10b603444258fa1138202e413e443f8ba60c943de86670aaa273415a839d07721cec4e3843f138a3c8c167857b0d2e035c42789c119ca17aa21fc3250f7a199c36789b9087e008c1a688f4887f0f442dc86cf07721cec1ef85ab0b06035c4e0851f0172075446585230b92206c3dc82bf07f9105e0f79027082e3a9c76189d50132270439c848304ae0aec42d877b0422324a090c3b51111035e1dc843e807700ec55f802f204e27245348a95153a16ac06b8a9f07ce199439a872710b6218442587f3004a172452b852b20362a5a06bc03b005e409c4e48a9d157e035c2dc86cf0ba60ad41c88121152e260c29b88bd1e2205ea090c7bd0cc60ad41c885d3150e16e43678a9508be16ac813852b0a5e11f42e48a7914ae204428f80b90f2e158c0ea88d90942050406884310a422e7c08a40d794d217142e982b50f7a2a1c1c8839d07b60c943338555152e0f0453c8353059e0efc34b813501ae0bdc12b879114ae213c05c812087830c943de86670d9e1ac42a086ea84fb130408d41219bde1c4a06bc6f70d2e0d4c16781350ab500ee20b802f1fca04bc753809907b2168c8138ec3202a1bfc7d19003186636f431f80f70d2a3a8c583877302420f6c4e48a69152a2a7c52b8a79152e117c32f866504ae0eec29587d50fb21f7c23088570f2e1fbc3c1872911b2128427484ed04fa1a1c30d80d501ae00ea178c3c103860b3c17844178dfe16e43de802f0b463a9c7f29021082e22ec26640098012120a472d02f15c1238e25489908d6326e4358802291bf1bd45c748dd8b72174c4f1488789263de419c851c8c5714dc7138b7a846308c40b545998872166216fc2df110d1666369862a885b166421684f491b73d1433d48d98b563a7a118ce1d04610bf678f80ce846338341188e3e85170bf414547c389262dec0ba87c280eb10ec03a424d849a372c70782311c85235e70b8e490462375a2bbc043206515d62bb85748ee7071c3b948d58b0a160c50048d18d02261c33a468994ea1cd453942958d120a52467c9e70e6a2792465c563063a395428b46918522181c14545758aea1a441d748c9803a1eec04b460d84b61832239c45f0b06033c7508472918f00fc79648c5864a0a140114555846a1552461c0d314d12306021845a917b132428b80711e75155629b8554894716ac22f84a9094501ee1b7807a831316e40c4489f8a6e1b4c44f40178a8a005c5df48bb838e30aa458c3d50f761f040a281dc8833168c3698418863b158c18e48ad88c600aa455c04f08b10c06000830091430f841f38ada913f132411a8319085a412a44ec565012d1a4e2678692913300842688d5a864700440ae8322912302bc17cc17305f11eee05787ba90ff195c74c487982e6146403381b890e716042c18aa090df1b9480147e58a862d6236ec4a715391b6634b8aa0840316f41008635a0c613ce7409070840308042798ed3204d080627982011da618d443c886f1ff6266231ac4f31da607c41ea8635094e0d1654f8735153908061ea84f30bf21b644b783d509e618d436c897b03b225cc81887cb04b21514253887512f225ac1dc86970af6212442788570f220a7435e887316b225b40ba83ef06de01ec10083448db30f5427985f910fd18d612c85b907e619bc31a86d90dba1f9243fc1f107aa076454b84f3094e))))) (q (q (q (ReplayFast.packedGroup 6 0xae45f28f9a88e70f2c0478ddb080e3df42e28ab714ba29bc53f873504060ae455a84731b9518ae0f18a3c87a71004315802e841f0f4c35682ab06d20b4c107462b80d616f436e83cd1f4e078c2e287450f82381c7138a1514221d8c37c83e50572095c203815b1e6e18ac50946dd80d61ae63e08735084118de57088e51fe913ee34b8efe89db182458c44018802195c1eb8fa316ca00bc6da839d1d2110060358401068a23040f6889288031004210c1e314411006035873510ee0d14460842087ff0a1442c864f1d750d66142846b0912158432e880d0d3a1cac186c66b004501ae0f7806a83f719bc7988b4e80d707b403581fb005e3a9c04c8031153214a42d48fa30c7e13b42c185cc83f700c40fd806b153214a42d484ed118d01ae018806b06b214a47aa8fa903c60c3451043599eaa1662175cfa30b464154301861302a5082620086d11e620bac31181f7158107ee104835912de00c4035802f1532147c2b0821f14d207ec543817f02c6278c5a341fb80d6087c0fd802e86b30824017896f0062406c7618a7915322a5c2938a9c86270f8c1ac421f8e020fcc59b8259079e0ffc79f80db0bda009c103881884133b9403541fb80d60fc438083cf05a607141d7825b03f60da41a4829f06262b0410f802883f702e41f88701079e0b4c0e283af04b62d2410481fb06d218dc76b8ac1043e188c0148a270e6501ae0f7806a83bb16740ee86b909f517ee1d982c50406325c1c3c38705e501ae03585fb03da25ba1b1c6ad06c517ee03585fb084307b44bd435986b21082307c1ed03c625922fdc06b0bf600c421581ed0c1e376c4b5460f83da0f2c3208e2712d917ee035810a8b33078c50e451781321fd2159c72f1f4501ae018806b0b322a6480c8a9f0a2e13b454f85290b061724408885708fe0acc543810f118d145e294851714d11666035802e8a2f160c23ec4a9001101ae018847d0796023c6ed8e271d82101c1ce83db206e22f47be85170a5201ac2fd8599157917ee2d180df1c8a38041218e668b332a443208a8280d701ac53a8a6311d62a12035c5991f4201ac424459994a6190452a451794de29742b48a7e893b12a4360849c88fb078c0188ddb080e0db450e8a231426190450a429d87b20a72159c08f11da40e214ecb751b7a3c6c7f2427d8c9e191c0cf406b9676179201dc417043a261c32780c506321a743754031806200ec4e5404b83fa0eb4035403b83de00c454a803b0062023c3ba40318076012c2cc89c900621ce47fd89d480631664813803b1ff6012c2cc803b006227240178fe51d4e04bc04c900316ea3e8c0878695138a18fc4e381818fee1db2018c9d50b5a27241f089d3006227047d0884910ae1c9c331829d0d7a21443ed87970c86160c254847d005e148c13e8391072a0acc06884a31eb610c420d818084fb197c04c81db0ac6158428b84310946034413e40318b5a27242c184a9005e00c405c83d5097e147c0ea863f045e158446585fb1e2d1666025803b07d616644458ebd1101166601d8e070076012c4e98ed31382190c7d088510fb6023c4d480a10cbd14464ea87351379133e26785108a5725ec39c896e89eb23a439d8a4e89b7263439a898a8097012c01d88cf011e409a239c5a301bd0a661f78efa809700ec7fd804b119e0a6401d834502a619b42f2437d8f5e1e5210ec66d0d01062610e82b0809707bc0c4804b05322a1c467858300763fec80a84ed0b92148c29581a303362a5c26483290b3a305480d8a9d14f2295c22f8f531f42190c34a8d5710a106260258299119e00ec409878f150e062454e86dd201a2dd48018a57152e29e434a8353115106267fd8a9f202a1be4409884b0b063e8452b83d501723a6431f87110e160df41df8a79182a2a5c25488130fae20442c1845f09b611ca025c1ef031100c61f781c507aa096405c81fd0bd600c40ea8001009603743b9860e8313166446782990b0600ec476818914ae148c2958a97098213242ce8c1509ea29e42548b8a831300ec0c4901509da17222ccc1ef0b31043e1ec85a302a619b410d82b10d02043c0ed45999026212c4678299007623b452b8fa1153a054c336821b0b3123b60e283d504b202e40fe85eb0d22397c0ea438b81b6037400e403187de07141ea8259017212fc07c869100610c061c583010bd50d161a287390e762af2474ca410e6a290a035c36900d5233e14c802e918f2a7423e8a56853300ec1f58ec1053122a616783bb1e110a6601d829903c622a245dc135040635e2454ce0714410a66445829910ef1cd43e0c1e314450a6601d81a51116078c76984071446283c3e08a13069a0db40128a1504060bbc42782cf0336331201dc03b11160a623bac9cb03c628622a5c6430a951c5e1f18716861b3b941778a0e85330a643ba830d14d51dd614c8aa8861b0a64186897103da272a38bc2171fe10c3614c89cb053200ec186873511762a9a186c03b117600ec14c8aa703c62864241885b109621dc80d8aa10af6376c53d429980760a643ba87171d4e02647f2812f20061a547d1863f08262944760840707d20d341868a6714ca0eec16782f70fef23643c9477585321dd410087f713ca233c4a48b3313ad1fde0f689688eeb00ec14c87170796376c3ba84048e2f270c0f18a10853316f414c871704021fdc83847178076) (q (ReplayFast.packedGroup 6 0x3eec6e5869b1f7a37343c087bf0f5e117c23d42e79b1e04dc66642cd858a0b842138f2f1a710ace1a480d9143e06262d183d91cea3a9c0a9862f0cda03740c4427d81b20d241078a8105661bc41ad82b306de09f410782cd155a0b1410181371f490b365148a471466080c162835b1b86354c2468d6b1b0238a42718e348567168c1ec8e751d4e18bc03e80dd04320acc08e40d981b229c2088cadd158609ec51883b5059e0d3c088832915d209e66c781370ed21e4410182f282232b74561827b14622bb437c8aeb0b62044457482e50d5618fc22f82c50a9a2b0c51880a10b222b741018fbd04f204bc3c084f9053b1ebc633427b9586168c1ec8e751d4e3fa47d1812f01322b6431f8fe281b30d2406c827b05ce2b1a13dc3490bce036417883b70b22070c14e82e90df20f7c15d825701422a041ba82ab0c7e09ec5ce8781059a1d3c45c837e85e318ec178829d05d20c0c1738a3286073a9c04c8fa30c7e401433287790f0a1c5a178ca391fd22bba174cafb05cf0dd43568c1081b3036452f42a3859e1be43d2838f0e421e7475b42558dfe07142d183d91cea3a9c7d1900301ee01360268d2681b30ecc2f383df06920a7415d82570cf2164405082550df20b9c06c87b302420ba4167821705450ba6050859103860b8410182750ef21e043d1874f1b1e073c58182e905ca1aac7dd8dd284ab02840e1825705760ecc1ef8707160a0b3c1a785cb0e7a2194419825505e22e741818b2a84ab028412b86fb042e080c13a877d0f021ddc3c8874f04aa3a0c6c785f50d31172e12b82bb076604843d9877b0b951a260a681b88cf319cc50f42a384ae0aec1ef87870f360a8c390832a8ce70ecc17085a307b239d47539003025e026434a8cc10ce308445a8461d8eda084612b82bb0f261dfc108827a8bcf0d2430e85e7041e2a022f3ca5f076e0aec12b80a104fa179a173c2bb076e070c3b382e7039d18761a48a5f0c3a287c7f48a808c3b187450f463b94523fa456345ff8b460f6473a8ea70ffe18bc7d186470c9e054c1b785fe84fb0dbc172827d134118762d183d91cea3a9c31787ff013204bc1d98fa3200618fc34a90050efa1e445a8864f0c8e0d340a985ff833e1f9a14eca7114be103414e85ff008a2a022ffc25705760ed450f80a1002a179e5568d8f0ed61dfc2e5c20304e90a762d18fe907b23e8c73a90031d4e18fc097869501323304802877d0f220a74540456584b222d22aac35b1ed514a61f08e888a1f15140df450d8a9a3fe40a487ff037513761ad8310898b0d3c741430b8a9a0c2a21fc355151d10d61aa8f6a886701f400e441d85a6320a205c0890aa640b20a5c08912b504f609e814b0039100661886d11e620dbc2b585610ce619c420580230d523d7c38a43ff9f4e274a1bec0d313850bde17b884886f7095c15d837a86933cac4e843238c863e843e3885085ef16bc7f942ed8cde07dc366889685a305fc6d541d38aca074c01480db0c3904460e18d8f098e044214ec3b516a1043e087906084c7194c3414253872a097c44a414187a21d4c0a0833503b507762c4880481f30bb43d9402d9f46193c25385a3050a0f640e2870107e200b41ff80f8831f161478b418b83de2a52016c285005a17640c5415582aa060c00281ef1eaa2a520c5c66b0bcd060e0c5800502aa060c39c8735154e168c2358031154640845ba8a95053a063a0c1c1ef0306062e0028aa88307055400281831bb62a520c1c031000a2a8c54a8a7b079619047138a8882ab00143ba40d58ea21db2002c1ef000901ae798829f102a0d22002c005204e001412985bd1eaa41c2002c253000a0114018806b04a6077400281831eaa171c54e801f02fe131454384c117de098c1f18f55093e2a5c26386f7119a14a42d483d10b06117c40187a70f521f543f187f902aa143c21984350d7a1afc0c586630aaa034406a84dd14ae095c32183c30d863d6c2e582d10839062e39586790ac218fc2b881da82ab16a41e88583106a14340aa8a9683073d5454c400584a607747aa806b0b0600c454c8183098a171c53c8a8706a60b3c0c5800504c729a411bc66f0bc9062e7aa84a71f46400c7f28ea714ae18fc34a812f01320eec22f82f706fa11e2002cf55153a0f8c16783531eaa160c22f8005152e3d540c540058dee16a409a843f0d2e0e34002418ba036295c321840083073d5454c8f971eaa29e41f881c50e0208dc7aa8a9d0da23cc40c186670cd6147c52b864303160f6c54b4237894e0a141ec8fa30c9e03e62f3866b0c7608dc06280f91d260c8c13143db846a17fa0eec25303ba065401741dd83ba094c1ed802e898b058c54343db9f5200c40bf85990a52078c2108ee5080e28545098a0f02c6190c101840107b6284437381f683bb077412942098572305a0eec209005d055626286b302aa0772239c1630d82143a200c257059e0eec10183130572404c3cd43d38f3e143a129c3d3080201ac129847316ea0d12239c40107a6094c035858300620d1454c8a791f46400c8068ea70c7e1a5454b80991dfe23643f843db9b5a3eec6cc425380d600c41e584731c4e05fc6ed818f8796389c04785291d82101c1ed8f7d069a063c7d385a31fca037c41d82210499063e344818f150a298c54982030572058c6c9418f8df21cd41298a91150629840c7832d059e) (ReplayFast.packedGroup 6 0x25c1c480dd016e3e1400e4733834a16621e3c3c705c20dcc7408f010b3111be237849a8e5f2a4455e847f15691ac60a383d1038a0b4c1f786b111c11cae337867e860b02741828a5886030fbc12c81c506011ca6503873b13e91c864e9873b13911c5e504873913e91c564ea873913911c4605689d51756271a385c9cd0a4a273a056c9cb13a63e844e04051812e09ec25b811901ba014400e409784be036c23180ad012d182e25b8ee6814b235c052860a862b0b4c14c800106291bee0e4868089eb13d439c88e8814b029446b46dd8b0e160c4da46c39eea08e235fc45b08ba3d8424686308d6331040ff46ad8082254a032c0650115081e12c83cf040d1666072836b1bb6166234cc02903a916662cc802f093e16a44e68525098e16f48138655139612a42de90270caa1a6446a89c913a6272c39d802f093e27342e4881308be0afc63588d28d332dd401745999bb6166232dc4a9139516660f785bd204e19540028a9486fb0df44a344d98b32273a210ca070e6a2822208ca490e6a292a1c4c11d023601f405b40e59bb603920dac42113a5065e4bd81ed13a903961b581b501ca10ac54c8197071207a450e8b75074a3f2c55a8a5d01321cec1914389800a273a0cbc1b5154603960da836b006215141c48699068a0394356803107120dd40cb86f511be07a42088a14832f14ec10081f11f9625e44b380990645039601885450d320e241a286ad0062151434c901507122a7454f865b0a76065c50b8a970386160c254845f0906002442d884b11a613640724515878a02843218fa110a21dfc7fb419786ea1acc0a780890982065c4ae851517451ab654a80310b7a07c40fa853b12e1196e100902b12dd06d60da8b6d0cb619e654c873b1569196e5b683450b7a09c432a865a836b06d433c8a988cbf07a450e41b586d616f432d865f0caa151437a86990d5a06d435f81e914461ac450a46bf953e2a1c358c4830cca217c3c487168d5b02f40ac46998d9e0c943de86670d621baa33cc1e90cbe2872339c25b0cc3046c73e811e8cbf2d2c32d45818b0a1604557465ba04e13c458545cb82aa27d21b5ca6506d6196a0acc08902b10dae740865f14d207c40f4873b12d228441b583a509e214ec5368a5114d6172c537427186ea0c9413887bd0cce1ac2138c54504e114ee2a2853a8cbf29a453981e90cbd0a0665280930501197e7f48a108cb729946ed89c303de29a232acb4b20c1193e11f881f047118ee0f6850193de1cd44f642b3842e0aca21ec0890aa631240df843d0de5128622f901d0a0212822ffd0050eaa197a2f3c4c10112312224dc3b50576305a1aac25705760f7c1aa821702421ec43db87850fe6126c2e4447d8a4a11f2198c6c108fe1fec19845cb8a4a0bba2d8c5a908f9167e3658d54860f12ec05e8659060e2212239c5930dee0eec05084731f42212442987a30e9e3eca2c8c4bb0176046a135c2cf07761ecc135878f1d05138e3378680891f130463d447b89823122201c2cf07c6100a239c643014231347d0426b8dee1ec43d987a3109609aa213c4bb1fa10f4e6e1881f1a9e08e21c7cdd7103e353c7248c4517710dfe2bd8697026e3a921aec16b1f7620fa199c16d1bbd09de62982768653123c618430395ae2b52178c20314bd0ba645f903281f7297c1018a808023004407d427b810a01fc00e41578c063ffc330411182221fec386400f801e055a06cc88901b1043e74a83fc81b3043c5b6810f0ec60362088c5b108e5036606c8187021e2dd483040d9821e0d241998b7503ea043c1a4833301b22a6a087c10f1d02044413d848b0de109ee0878e8102222b2c0c380d9159d04465408111021e411c7cf8e8115360c0c0874111821e3a0417881110b3e122c32a82110e2a1a5413d8cc11d02228437c8a711e960eec12b8a8f04063a7213dc1110caa043c7408a9b06de12ec174827986b6109a088c2f10e3e0eec0878e8106ba09ec5888b0915fa0b3c0888a3f198209e2088c10f1d022bf40c48329022109ee1ae810f1d02061c06c8b0103ea043c74081890ce609ea1aec10f1d022a6c08785ff06073a040c380d903e90bc61788abb050b167c32a87150d3a3eac1c8865b050a07345ff802285e3043c74082f10ada10341818a9a86533e8c7f28ea70c7e04bc04c8fd68607043c740818701b22b9c0fa810f1d0219ca178c10f1d02061c58f80d916510ba61098fcc85b30b6409f8f388567385c7ed8e4c82232b7c0888ae6821f297c540810f05d23e9c0ad8349079a36bc5388f3705720aca174c10f1f5a0f347aa85a3011e101c06f872885af121c08c426784ce1e6a166c5b1065a1b040b183d2821f043c830426787761e3c1338742818b191c32780c50632133a087ca5f15022a6c1a4810f06ba3a9c04c83790599043e799810e8423167c32a84bb0cb620c438a410f821e0842159c2e3110d0846830821115962bd41018adf057227dc1af825707763e8c801900d0c7e1a545888277026a1f72108d06120063f9475383490d2a04bc04c8a7114be2a041b08203076a084417d41159e5e207c08a42ab80e237f213ec3570a5103661a480d904fa2a041ba86ad05562d0c327839b07460b5c06281c917c20aba13eca5f056609f41a482e9069e2a3a174ca8f059e02842c883b3058a080c173820305c22ab4172854d0c7e))) (q (q (ReplayFast.packedGroup 6 0x53406480b3085629fc1278ab51c221d1c13685c30112154c7358e6d020e123a136c0c9007202cc0a6809510e629fc1278ab50e8e38442158089098239947318c7b020f0424083424f9546168c1ec8fe51d4e1c640978fa301321a54254845f0c7e11e43ec87df0f221e0c3b69005151a100453740b383e200e4439814d019216a4059824f12d625cc292826d12f2169459a426d9d4e16947d180990c7e1732127c095016600e41da80c90542093c29185c30a4a29f455782d90c860224260885110aa123c41c87db0f72106c1098a8b08ee05ac136830a849f02242a98d291cce093c722430b87ba4112150c039029a1c747f28ea70c5e01f424740b383e200e443983b5029a032453d89711542131c29280b3154e0b641558697109e04bc3c88203098a2a241b7814a81673f94753812f1f46400c04c863f0d2a13a43f8877f200a0624535409583e202cc04a814d029200e40648f9f10021dd44b5897919d2026432188510efe1a9c34d4095816600e44cd842b206e03243a8877512d625cc37c84c70a4a02544bc8ce90d2e190c59a8849109e1fbc23484e5071a11b43538c26812b02cc01c814d038a16f437f85a307b23f947538895027602540a985e309aa15f2059c14d007203240598149100202647cf82e5054216fc1da8a7b15462aa454482c506150a8639782a110c50b961b7850c816700e40a68089098211ec24787c9016610bc2ec8f7102390b667d083f90db229ea150c7b9076a2af454183e1058a413208bc089098211ec7b8811684ef080c541422d8b7a08267f2813b1d4e168c37f81c51f46054c2dd84810bc62e4a0a8cc2309d100e601c815103e70ab452b418f86a23a0a0a8c151007225bc2568151019229e40a68f190416056610184b502d505460f88039029a03244b5848b12f20ed4353820306b6054404c81590c9225ca0acc3b50af60c44428838317e905467fc8d5912e604bc34b8b310af500e60a68fe7073e05640a8820d072a0ec41d3813b025e3c6405d80e90396061c0648a7914ae07cc54b8a9d0ee21a5c2bd8eb9109e21443f7877f096e0b941c58a6904ae3424101835d041209dc2e1803882b30534106839507620e441d3813b025e3c647f380bb073e03240ac84bb05ca109c068838b204a063c5298a61045a296a0c7c581071e0a842d5818e8543032416c8a7c831f40940c7822d8d2e15ec1ad8b30831f4094064836b07be08b42e1835514ee063c4248785181e3c920c7c18f0c7e0ca2116c0c906ba08b42e48525056a29fa116c25707be204440d87850f720a841168120871f032454182d984060d742e182d882b308341ca83b1074e04ec78c8fe701760e7c06484bb05ca03441c584eb204a05645298a6109ba296a0acc4eb0b5605641c7843310aa1ee41fe837b06b60daa219c37b14da15ec1b5438f950a137455842e5908210cc08b4159957a0dec539414d961610f41c781590f4a034406485bd0de21e546fd80a10d6e053454f82370a2a29a20a6c7a501a205641c7858701921e5421e8dfb0b7a1bc405086b70952117c2d581c30df221c40128a690ed6036c06e814d0b36153435582e509ee18fc31c46b78f3e1d943cb84a30862179a21ecb0b097603243ca85bd0de21e6c21385530406170c700438f82b2285a16cc5531c0105b62a98bc106de1afa0acc1e902b105a60b682d882b32c2c50780c91426056411b8a1105760324101838e82b3056450c87a509521df41f080d108be2f7433185e482b32c2c0b4878702b21df20b4c0c90f2a16f437882850ed618f450883df057612ec0b4843d14360d34188463d8976138a0acc3e10b7a1bc43d280d106f628440648211097602240b4855302b21adc31e8849090e215c7c6867c8f4b12145854515802a145454e47a3840628da0dec66f0a9a3fb42b58561100e408c33d417186de05c40de47a18b563dfa3cfca170b1a1e223cdc7950b7a315c37847958f2a29e2199c36f1f220fbc199801c8f2b07a45094733859e0d3c3d644a18b521282285c1e9149505a62a6808902d110761d9830a8713172440987ed0a150c2e1a78528855714943d0420f8a4a2cd20e0c9cd03da25ca0a7c2e10e6503261e380c9204e03241e385bd029e055401889c11396418424f870b05de2dd44e9414f819216f41e386548193032420583c701920b8420e80e50b7a1bc404481c106ce13040a787890aa6083c6248389037e1dac2188dfb02c23e8475a8834829f053c18541c18192130404482e1083a039427f855306ea31240e082ab037d1e4e54381e914291076064855306ea0224260900708391df63be8a9e8f13286c0f48a968f0f16b480a877d83d2288a20ec0890982070420e811c8ed72a740f48a208cbf197c54c441d81b604f2064c76b09e20b8406480e51f9606166438e53028e0dd420e81848eeb2a540f88970830b13fc0c240c98ed61ac42788fcb190e394c0a38375019206160c287738aa606ea156c1f112cd03263b58fcb09e2321c7298375028e1ac45f3803d0192097c7898e8d0ac2158c1e8854510d626dc568839b05591dae1e38b0a8ed3079c0f88a3a8b4b23cc0f8868688cb11942d24751953e07c44bd460f8c1e23ba388c1550e211d0e4b681ed138d1cf650781e712cd102e1ba840a804b152c0124389961612ec2de9061011231242498238816f) (ReplayFast.packedGroup 6 0x40fa155c1ef1539057e0e1802503de057c7d7848b1539057e0f181ef004a081c0af828b9f5a06d20afc2e11482057c8238a2502b628ec14988ba84d33f9c01241c3840e070c13483c7138909b605e828a84d3009410385bd0caa27120e1c025040e0b840e18faf060e0a4c134863d035215a44e142698386101c1b682e1004a0a4c1838faf0976081c0d489d5040605ac2e18e01207e1b9c3608e08849f02b41d341c3804a093c1d3812f1fce081c4e982ab139a02b60568121817612ec2c88061023d02b605d802b08c6182a03dcf5509b10096103803102aa02b401289cd0e1609a41038155070600c44e6870b038500961038155135200c4056870b139a273c4e5812100f600947728e07019227044e98fc7138901ee4d489cd038e0e0c0ad813700f6274c7d48ebd13aa0fa42038d8b207e1b9c3608d908243081c0aa80ad006216f483089cd0e160484134c20702aa00c44e789cb04d227140648301043e271c24e89d484d3081c0aa81c3939621f415689d310263a9c3eb85168243081c0aa826d139600c44e789cd0e16070c4ea89c30706071c10389c910fa0ab44e9881b1d8600b43dc89c11e4604820e1c2070b62270a056c155040e070c1348e071396274c17a8ee51eaa270405688e313510bd60e18269011e0096103815513aa381c4e989cb13523b4c01289c084d3070c11b820702aa16f483089c91396275480d849f0b060f844e089c5077640344e98643058a15520e1c155040e070c1348f551f523b944d489cb138202b447189d284d3093c10381550706406c80689c9139627044e189d306b6035a127c207005d070e134824f040e055401881c30796273c7d38e270e21070e134824f040e05541c189a9139627044e189d50d4a070c12b847307fd0096050802484d3093c103815507060bd42e18355201a27244e589c11386275435289d30576095c19180d7167a09a42a48c5085eb093c103815507060bd4103815513862754241885b201a212c056424f849e0554103865a86ab0d540f484cc86ab12a44da424fa036081c0aa8387049e00c42d584d91396270c1aa89d4870f081c0aa89a885eb081c127803102aa0bd40f489f313f60bbc80c89e106ab1994004835509050bd61038155137e26b44d9848305ea218a1c1c1c713890e064c3866b06ff07341ed4119811202f432c847b023219f40368de109fe0394183435d8cae1a0a1aac85b10be1d3425043298cb2105a185c37502973044044848f0016052a17ec8a115c20f8c57f420780721fac10342f58f720ecc15f8f80840f3a0401c8089091e1214260847b0836034408f8099017a10c42de81f505fa128a09cc659110a0a4c05e813881670be405940ab8156096410380a3004e0be403e894d1cf10bbe01885ca85cb0ef41bf42d98b161802156c5830f410a861d984c485270c1c21342758b1613ea103c0b5040d09b62308348849f055436e42438d92133a120c5d90c25084e1b58ad8838f0b842cc40e585c203920c1c18703050016233800482ab061c0aa40fd87de03f20dfc3d71d21063e0e3889882db284c2b48a10829b021c742801c821f25ac0f38a1280733a0401c40b386ee143a03dc137055500e603d8a5700f602cc0878039153a2ccc4b7410f8166160c0878fa10c8621443ed8089091e106c17785c31eb5043e01c807b153903e604484c102d9005e36985450872005c22c403980720534067cfe502a6177c3698439034e2efa01cc14d007202cc03d842b0b523f940978f9f0b0625bc54b84af0a4a131c1c44039829a3f94753862f00fa00e47cf871d091d02ce03d8039152902561dd8203031d01ee03d82ad00f6032452983b30072296404484c11892123c218841b042612a40b5835b012a02cc3d887b30f2e1f5c25185f3019d02ce1fe8ef107c229442718a62812b090c1208d2480f706fc04a80b301f2043c0f8897919d2190c427885110aa1e443bf87b90a8a0ed4353830b06b617ec4b6812f00f506fe04a80f9021e05347f28ea7025e02640df82930ea20f841da86a704060d6c1fe87b30ef61e3c1c38274837f3f940d385de821f0324083c1f112d503e604a854501f202cc06481070112093c0dc81bf025e0d341b7810f1f42190c42788510f221dfc2fd410f876a2a4413b83dd059e0b1408782f2849f02540b9814d02de0cd43e941078a8a160c54186430112093c08381be849f0ed41a6836f14ee0b141ee8f6a820f0ed40ba8a7707ba0b1421a40f9829a3f94753862f00fa0254054902105f215140df886f0fc902ce0598039029a032404a877501f2052429c86fd1002012405482f90f8903e65538a7b15420b6442787910d2e0ed4162820306b60bd41c08310816700e43ba8039019229ec0a680951fca3a9c097862f00fa05cc1da8545037e0d341b78a89058a080c16780f906150256083814d016640340a481f11002026404a824f12f20c8c4b4424f812a05340598149100202640648107049e403417285bf076a2a4453983dd069e0aec1fe87b30ef609dc24d4095829a02cc0a48801013207c4083900d012a25e42a58ce8849f40345418fa110a21f6c32181490ae2200204ac09507e6053405982e503b20e5417641078072032453d814d012a02cc0a4877503b220041728391072a0264544834f04060bb4535846f024102ce01c8873012a)) (q (ReplayFast.packedGroup 6 0x34c5a04159800a0054445842b1dca0fb40b183cb0ade023c713817f170a05620b1c015000a3a04085415992f225b44b4894712ce0efc10b816317be053a03dc0d30bb900560ac807b000a15b41ac8015050a03e44b78b07161607cc3ba897d1f460eec12b809f0c7e2324402415983e201ec002856d06b2103407c81f312da2c2c8018695071101ee03d8005204d01ee03d85c7000a0b8458585a11cee04b40ac81f280f700140c0807b161506062a9883882df00140b7407b800a01ec543816f8e7607c44bc407b800a01ec0fd83f31fda158412982ec825b3cbc6a981d680f700142e2812d06a240d403d412d800a03e42e2821705c2060481a812d02dd06064be816f044603b446d416f8aa6383a096c3d51d92088c4f18fdb0bc617642b086bb1cea06cc37540f992d207c4534407b8aa638ba01dc42d1ed21a7c37d40058076001474080311f5a12ec7d7807b0b8e376c18382310526078c0b5850104060c02062c3bb04060d7c17d400580f600ec0028e81018a3e9c3b186ff0b7a13640e28fa30b463a9c1168fe4818b00ec740807b000a10840c18faf03c6104203dc0c50076222c002807a818b3a0401d407d85f204b400e403b818a03e4108807d007600c203ec07d018a03e4108818302de1ce400287170312142a0b7c0c5000a03e410882ef018a03e40b7803b8a8a130401d416f82de001432f416f818a001407c821103120bba062c16f0b7a418403e80c502de00c4245834482df05bc39c807d018a1bd43be8255068905be07c888900fa031437a80f904aa0014072879514d2295c03e80c50dea03e412a854505fa2dec54383bb04ae17143be82b9042e0d4461782a2822f080c17340f980fa0d12062c00500fa031408b848b01f21c5c315873903c2292a07cc00501ca045c25d807d018a0a4c183848b01f21ce428540f9800a2bcc07c8ac8822f01f400281830e2e03142de82090cbd031630484ed0e722cb203ec237000a01f408b8285018a172c0f789ce822f01f42de81170062046615a83910eb5045e03e80050e5207bc54c407d80fa00140728117018a29fa08bc07d000a03941c3407d800a01f408b865f018b0c9415a839b0722090c0628a4d1189045e03e835500fa00140728117023212ec2e3879a822f001403e865f0f7a199c18781170f7a199c18782b5073a0e442e98a9d0f121e4c50b8df1069a052a03ec07d20063e8c2458ec30d2a18fc0c0407d800a01f42e9867880fb0014072807d097604641068fd1072209dc15a8a9880fb01f42e2800501ca1cec5398a91156a15143678325056a05bc18e82230722147c10b8f7d14c2080c6dc407d8b8a001407287eb0e022a642a285b90d9e1ef415a866707223df40b7831d11ba063c0ed807d066905be15a839102de05cc19a81d5034e052a0a7c2b90406095c37b83e3059e0d447e087091b4d00461c9903a800b093c740814f0022222412780111c0e00141278e8100223ccc7d681551f4e26a41c183bd1382272c4e38115139a0b9e167835105cd0c064ef873513b909860538682822b0e0c10189c080b7080c5074011849e3a0400285c50b8e08c40f1888103c6101c1b68e8107da3d94772839505da0e0c02d84bb080e3a047b28ee506da0fb41ca82ed03c60e0c02d80111396101c1b683ed1eca0e541768b8504c100461058011022909861c18ee5049a1b9c0d489d313861b8c1018643057219dc6e7405b84c205ac02d881f023d098610181a88463171c74082310a22055425d829302d60c1c180873504c108c6203836d1d020fb47b28ee507620e541768b8506ba12ec149823086bb05544da89bd135e26c44d583e71359093e127839e81f3080c2e080f8849f13041c7835d049d0e3e1a2838f073f001401741198c7a12ec08c41bd87e606f2130ca2b040628d20dec1bd04c20bb21c0c4c10bca098c1c0438f89fe02242f2847b090a19ac7b8438794f21cec54143558e761daa08bca17152a2a7454b8fc714ad001608b8fa30b461bfc0e284ff0b7a00147aa84e71d6236cc1048fa7045b3a8c094886884133e7c1044005822e122c00281830e2a045c7cf800509fe08b2002c11709160e1c0028355038e00b42d1846b20061a544e289c91382270c4e3838987663a9c7f28099025e18721c3c11706aa3e8c2d1846b091618fc801869503033f940978ea701323fa42068d09055206041b58a7b0bfe294a0c0cfe5025e3a9c04c8181070e3ef4533418194b2060452a438786b60ecc7f2812f1d4e026433842a994f2295c7de8a8683171bdc34b82a8822f045c0c58faf0689062e08b818303162202127c5c501f1062e7408345022f062c1aa8117049e039e25d80bb0e92046c09080e6822f062c05d84ff041a0e4408b82298d9a2ffa0c5cf5503160d54044840b0982154c2478c49107208a4027838684ef1cec2e3816b04ee29821c3c5c50c6101f603e863083171c84002c00503150d5611b8355011e0d121aac355011e062438a4355811e0d147f3818286031e8c51641c38386057c17ac02503de078c17a8faf169629e217ac2070b7a41841e38a1282bf0bd401283011eaa070c0af852703de02b2180c2f503860b8401282070b7a078c8308ee5035218f40b6c29302d90bd60af81c30a4e00940f782f51f5e02b61d380ad152d0bd60e182070b7a410483086411aa2) (ReplayFast.packedGroup 6 0x40048031008a042c02d8117012f0014012826d0191016e1708005021600940228ed3038612ec26c8fd100b605ac2e185411c0101160858045002a060c0e38005060e05b40d44045838e26b41c1810b000a009418389ab052615a2018c009000200ba004c031011e00c40008009000a409c01280bb1696025c73b83a7025e011453c8a57024219a454b857b0d2e213c026c7910189011600089c880630004004804d002a00c40c183cb03da01140e38585000a25ac0cb8969077e0304215848310b6212c2bd870f0f6a0702060c015032e07b4713815c806300c473b80051386043c0568645008a251a018c045015a270c018842b000a251c083875f02a21d0a056c01513a9013600081c7000a409c02682f513d101360028001204e009453480ad01820014441800880033a040028207001216f4000865112bd000600282070072080421585a90b0a00547648e77009a2a5c54a8525025212bc0004129800a081c4b7404d800a081c01c8e77009a030454a84a501f1030600a8a9e809b001401c8e771d92081c100842b0b52161400a89991326264423e8980800304a42e480011022215c81c400982aa03a40f680c10012239c7408a408013055406087411d0205540028039018200242eb8a2e8013001401c815f02aa01342d684ad0d6a155c004415f82aa03a4100842b018214942ea8768818307b406089d301823a0454e40c181d203940d980e901810556002815f02aa258c10381b482ab057c002816f1f5a05540128e81128905be0af80050b7a257c103906082bf057c0b7804512f105be0af8005132e081c0b7415f800a050c0af814301830014060902682bb00144b589470c821d0a026c015009a288c0f680e9002a05745908e8114190576002815d02bf104c01c818e82bb005400280c113f5013600a804d02ba00140268207002a050c820404d802a269c4b289991d022564026818282bb2c840228a4e800309641ea81c50d8a29e40a38367011a000414c4159829205640b4854d0f762f640b8415185821b04159402b817612dc0154107800a05544e5880b021d039600280c1894e00e200ac0050b7a005408380c90182087c0a890631f96409a060c005020e03241e780c1002a16f41b580e5038e070c8318e77028e05747f487530ac230c43ba815f03e22a5c29281be82bf40a42d4800512e625e429284c70dee0ab422f88111006154c6654107800a041c10380c102be07bc4e2415f8182005453c4107818200540838a78825316a4002820e8183030400a80050b7a41841039062818304a40028025041a0e4406081ef040e057c15a89ce825300540028129204e3b2401c415d83b2409a094c2e1000a075c2dc86cf040200c401c85a1056a0e442488e751e36057409485410a35075e0608015000a10ac81381f1007225cc1ac8e770a4a25e408cc87d0ee903060eb80050182009410380150b7a04620ebc0c1000a00540af8a9882df0aac4fc40c1802a001406082010072409a060c015085616a40029027007239dc7648b070d0e2a5c29284c7166a172454e80c1102500ae30584630055050e0028268806300140188201007100ae62f85350852050c13d84550055054612c83f30cde323a08bc9c503c6284a087c00500722702022c0051f5e009200acf55002a222c002804503861362022c10b002b00147728038800b011400a8117000a043c39c8b7503ce288a087c015008a045c0878b7520210056002810f002a2a1439c8a78822f001408b4045821e0d14002c151000a00540b781f1008a25aa0b7c16f02a30014087896f002a29e40a88fed0ac2079c50b8e8d204d0546087801514f203940e38385152e14941b5800502a2051c7468561186206fe543837512de038c4618553036e085c6b04151821e07ca08bc211021f045c3b1810f022e3eb40c18015138a045c0df8151002a045c7d68a7b079a17e41b5810f150a0a945294117878e043c08b80151d0218ea08bc015000a136a087c117021e3f7404781c6822f005408b815103da27120a8c015000a25aa08bc56f021f00540028195021d030680187ed0d2a0542026cfa70e921cc200ac015000a030408b804d031e0d12026c11701820b8400281d709163e8c20a8fe51d4e054c253861f0c7e024c0978099045a07c4026866d0d4e0aa41f782b6809b03040eb8ea71fca001420a80931f46191c80186a907b21bfc08b81c5002a0132116c015022e0846002852a809b0134104c55302c5075e08b80150689045e06080051d02063c00a811703da3a044404117818200147408117031f063c20a4117802a001444940c1800a2c2c08b80c105c200140df873c822f030470380150412060c002811703ce075c30789b5054a26b20ebc11703ce00141048265019603041e682e105120ddc79b830503ad045e1dd80150412060c06080051d02253c4a28f331f4e252c08b8950841303047d681f3800a2c2a060c015000a030443681e709e9030600a8e810d72001430d4067896a1b6c21485490286114c03380c11dce22b42b941bf9b6a0e740df41d780b628541a88d3483671cc40c7c0210a41058e1b7819f0de505662ce8f50822b018c0be4015802a0fb4002811505d61cfc0854115802a3b941f682e1000a05640f68163079615bc0478e270e860df408a89c301c63df45c28b388313)))) (q (q (ReplayFast.packedGroup 6 0x26740800880eb04140798cf080130014215800900ea09643e583d50a8a021c1178e99051a02bc040807d01c217c2040c43b010222aa043c00508560f542a28087012a04ec0d3831d03b61f943dd40958f960f5473a81d511220c72043c0050856002425387cb04b20f540ec8545111e21ec0578691052901d63e5854507aa1b5c0ba8333063a02bc0ed4009800a10ac2a28009007316d41254009800a10ac01c86d70d9e0fd411784190f9639dc1ea81d90a8a038c30682f900123de403a8097012a39d40dc85610a32111c3414075800a10ac00d808700e90026000800508560be40dd812f1982002201cc0e3000a10ac3e5860d05f2151418e827f07aa39d43f28038801302b400a800115762ae439b8008815b00044c48995134626944c7899f0e6e0b6204bc3d5038a051409d80390af20b7a04ac3d50ac61344458857480b739fc55d4039828a04ec3134009800229c455284a51575001600280091f9200e40048fcb09e2061201cc001007200241ba80050d623fac0a381c5167e016c7e58e8d1762159c04a809707720b2c547843f15761cdc2944097800200247f58a9a812b09641f987e1166e0a6a02dc00100123fac4bb4039807200247f5803080733fa4004c297005600147e98001000a002400a80390e6e009402d8abb000207dc4518a5f0d4e0bc43638067154a029c25a872a80cf20943aa8c1e80b7000401c801500121cdc00281fb157500e60008039002a00241df8005004a019c06188b3151e297c1a782c90622016c2948aad0d2a2aec0a4854d1ed215ac7f64067811a00041df81fb15762a3c552858f008a3b24770403980020054004800500721cdc7cb8aba80730004002801500123e5c80b803901861a9c1ad831100ce2ab201cc005002a0024012808d00023e5c80b8095154a2ab42c7835b0d2e00e204ac25907aa0fbc0ac408d8002297c5998aa480b70efc1fe832f0ab209aa01cc2cb065d00260008ab9000200e400480250916400c7d186950c7e297c5478aa50d4e0bc404f8f49012900e68018fa30d52191c10440098bae001601c8feb000a2994740808d001200e47f5800500b6025c73b8a790ede29ea04bc05b011a002401c8feb000a025c39b864514a5025e7f58551158a1b7c2598af0811b00e432680051fd62a12004ce8100723fac0028a830c9a3fac004405b80723fac002896a807300045388e81007101165d5870e807300040028039005600940a38375002a2a3c0db843f01c6062201ccfb70002001401583d1028e0ea447083630d2a00c401c804509e20054552876f157501160008995134a267c1dc87370b161d64387403987a2051c1b782d3011a07146808fcb09e20a02018c001157100be0008fe9157100ae0008a80800b3cac000802b000a0efc5018a7112ee0b0c017814900721cdc55d85e9151e0b3c7648a5f0062095c37b858f0c86027c60586ef173a1a543c0855d053a20b201cc001005e29c44bb80051d92297c405803180ce2a92017c00114e200ac4bb82c3000a0b845568697005e297c12b8c0b154a168407180d3025a0bc46a6402f800200140158977005e1cdc55d8aad0b161a5c2638a710dee061c1ea8e77154a0604547855301c616bc069845f0956085c018878d0faa21243b682a10eba04bc2fe8e7503aa158404c89e308ea35246b040318f0a200c1c686a2805f00045568a710586280c26e402b9e563a0400a4005805629cc002800114e200ae795802a800b00141fb82e10c9a00267538fe51f4603dc004402b80022ae400280250002129c2458a5f154a3e8c04f863f200a1e043d7900d03ba2ab2012c00112ed0016740800509720004002848b163900160028a9d0e3e0b842d183d91d4e3f9400a8e73112a024c004cfa30c8e400c30183d90dfe07142a8869d02c6002200ac001153500266968d26800b000400480050ade3eb425c8b2e800b0004002848b00133a0400080051f4618fc2538f9f1d4e0264004864d13322c545868acd0956117c2c483bb08f21d5431b400980022c244ca8adf16222b2c255845f0b120eec15e82570ead001658e864d1641000600081e903de00244d48005002a0094004800103de2d2c4e2800103de0054004802f000a00944e7803100562732018c005002a009473b800103de00244e08045007208341ca8391017600c41f0857b1092213c42b8777096e0c9c33182af023e085403b835b0e59011600a8005004a39dc01885ad001200040f789c113860dec0688590807300540a18009000207bc4e94031801200040f780ac805f00140e18015801200040f781f1128d002600083f7000a16f41039063001200040f88005040e00e4100897507ee048c00a8ec912e625ec017896b028e07f41ba896d066205843b9402f80020fdc002803903e2081c10089751cee3b24072897912e6149408c4009800207c40028207007208044ba85a907ee00542de906301f225ec7648e77133625cc23e87748003016c018802f012e00140128009008a00040f181cb138a070c25d830709b206a42038293069a080c0b582e50b86273429b8e0080b7002400081e303960e0c0e38005006200944e18307052615a40d4402f801200040e5802e806300240188000808b00040e58005001200c401285bd05164182018c1cb021500267408001000a081c0e58b0a8003) (q (ReplayFast.packedGroup 6 0x26e408181c507a2127c29d80c30352162c06b81190a3e02e42b381d510c20afc1b089ff022e0004778863f0f62032442b882b064a00d208bc05b056a0c940f280c881af0364018853b03522d2c0aa83d101ae0f0402d40d7818a0c8c7d080d7013221241ab81db10ae054c2b08c310069040e00a9061018a0afc081410584e2016a081c375018a1bd446f89d902a500be062802501c6418c38d802f028e13c40aa86df02321f2c30681f081ef31c406240f38c96199c33f40df8e0e037c795800881bf3cac79980d901be045c002889b0855037e06c906281970d841af813a813f02740918145026e058204ec1d70266041204dc2e9108901be19c806f044d025607484f2808f03042c680c2806b031424180d480330ee41e1810e801302740e38e81013e03a404a80f7013600242eb814c8013027c04a80f702d206fc074809b0012195c00c828f0bde032c0278867006a38cc714847101e500d632b83d705220974147804f0cba1224204869d0dd219ec011862108b1006632b83d7003200d41fd828d0442096c6f68bcc806b0f5c02380348197195c1478d39009e34ec32e84891cc21b943748d2f1a82350c0818d3e813705a401c811902d2037c04d80e901960f3479b82c7010234ca06fc0df080d05a63b18fe90ca103de04a809f01d23eb40b48095013e3eb432840d381a6031204dc0e90135025604f809d02423a0407b80e9029e023404a40f79d0200bc04a40ad84c61bea04fc031013a036407b8e8101b2027407b80d9015a418a04ec187013e00c406c809d0681045e06c818e813b03640c3818e8137027404d8116825f25fc130409f806203640128763030e073c1e68daf1f5a077c08c80c10056054c0aa80c504ae0af404f83bb1f46400c7f282cf06a618fc34a812f1f39073e06c841320e105260f98148836f10a422c419790f21eea0bac14702ea21aa0c4c1cf026200aa0c2c20b1e5e010408f41078d260b740be403981d200e432840f981d23f2c01c409b8136061405080f88137027c04d810682db11b441b884d0301050e31980ed0ce904ce099814282d33fa401c414d836e062415f819681e7053407989d902d9025e04b810e82230d6c0a24001800200c2070c16901c204440af41f5842a085c14f8152805300a427041af8b2a06ba0f9c1f3141e077c0f0896714ae130c29e84070a8e29741b686e714b629542db82cd14c507ce0c38744815f02bc0f8c2f910d5037e1bb818f0b460f2c06c80df098507be1a982cf0d2e37a20f6c0890d8611ea0f4c07d06f1079e302868283c7039410b816883bb0e4c5cb400180020ee47b541d98d8e1a8437641b3817a19647fe419d833a06ca000c0011405075e00082e281b3000406c41cb800210fa0e3c0010691070e000874a8383000468b41bf800233020dec001202d06ee0008f4a837300044f841b780022f5a0dac001116506ce00087be835300044e841a78002276a0cbc0011309062e0008ac2831300044ca4185800226720c1c0010a61060600084b082e30004296416f800214ca0b6c001160105a60008afc82c700045914161800228120afc001162105760008ab282b3000458b415580022a920a9c001151d054600089f6829f000458e414d80022c220a4c001158d051600089ea8287000457b413b80022bd2096c00115f104a60008afa824700044dd41218002282a08cc00114bd045e0008ace821f0004565410b80022b4a083c001148904160008a3281f7000452340f98002258207bc00112a903ce0008ae681cb000456f40e180022c7a06ac00115750346038806308ad02ae0558e98819f1c0c382802281930e44421409580021a3a03ac075012903160008a70810f000454d807d80023dec06c8ab900023dec54080011ef6287c7bd807d010e03140008f7b010e17a47a58a8f059e0e0400085e911660ee437b8a5f0c86028406481bd14e1032615d8fc2818b00042f4854d03ea0c1c31e840f14be29c40648568810f00047bd8087155a00047a5800115661a5c09b84c7018a000454785af01aa157a062c1370b2630c441c85a70a46117c0c540879ef6000455681f50c7a0c1c043800119820314064c0011e960ee43788a71029e2a3a043c4bb0c7a0dbc36883f1116e09844808ac11d1501f60008f7b01b22ae40008f7b15763dec043807d0e6e00ac06080c303ea0c1c1ad80c581020b92061c001155903060008a1e810f3dec04380918002036455c40879ef601f40008abb00023d2c39b802b0002163c37b8ab3155a117c17b857a80fb01f47bd8001076e153406c808715662a0455d805b151e1b041a782cf083a11fc399885b10ba05843c7879d065608ac179812f0f89021e2a6836f02d2022418d84c1090a047c048814c80fb00047bd8a1e80db01b46f04027804e047a033c025007300142158545007200040468a9a802f001421585450072000400b808d00122b2c5848b1d010e01f40334017800a10ac446871d002d0236002842b0a8a00e4046405b8002016a046c001000a10ac04685b91ff630c407188df14e201ec547408d800202b400480050856405c0158ab914be2aec1648737011a0d6c1888aad0292317a056c005019e10aa04bc0010605005e00b8152812b34740778d64811b00040468ab8810f0004565820315e9020600080fa80fb000456582c71329) (ReplayFast.packedGroup 6 0x12f401284b500a600540f581c70072005c2a1814700cd014e26084bd20c50106047871a806712f42608025006600f616080c4806700f426084bd011e009401985d0807b12f426080250e3600ce7408032807300142154037807a01040ee403385960052009c58d1d56229a005c00b19fa004c6e182511b99004e0198dc7001633f40098d9300b2372c0c98dcd047a36c403986290106071a019c00b19fa004c6c9805500b2372c0c9850503061ff469e84370c2a3732009cdcd001633f402c8dcb179a094419f80131b8637547b981c31b8d004e005810319f9002e02c8dcb0066004c01b84431b9a371c30a805300ba0c7c030800b1b2601bc19e8db11baa017c21b87cf1d0e20240b88efd09ae1a142bb8dd28017018401c80370886371c6e6861500b2372c0b2818d0fa235bc414800b1d9a374a030c46700c2014c01b84431b8e373430a8043002600cc0b5806f1b62017c21b87cd0fd2018a02ec03900b2372c02e818e80c70604074882e80c300e402c818b1b95017601c80591b96062c01c818700c63b2a029c03900b2372c0d18dc2807300dc2218dc71b9a1854009803302d601646e581830ffa34f424c84371a9a125c02f817a806f00cc02c8dcb0e46301401b8d33007201fc044810d038e068c0c8819b1b86364c6b7812504f603d404981751d9500e601b8d33006605ac0b48827101d00de0198dc502d604040b68dcc802700cc0b580591b9613fc00180130112043469980391b8a00dc23680531ade410c6c985051b8e3dd46e68db10c2e0742029c4df033605bc7568422807300cc27f80030026022402c8dcb0886371c2828d93208635bc0cd81c6802700cc27f800300c2004c6e1803900a6010c04540538066004c6e180531b2601bc6d884ff0006019402e8dc70c3201b46e8405d806605ac6e2805d1a6607446e64065802603bc6e1405d8026370c01c803309fe000c0308ba680a701646e585051b8e110c6db803309fe1892009c03309fe000c0b580591b96014c6e3844300da37346e28dd1033a18440e88d6f1a66004c6c986e11b6d014e1a680591b9614146c985031baa0cfc11f403380b2372c223844d1b9a371c6e280531b8606746b7806500ba14140198d9280cb014c6e180591b9602240d181c680bb01646e58dcd00a6370c2268dc5088e371c30a823b1b6206746b7803f00ca00cc0c38d9303060174078418f833635ba029c4c100a5062e0c88d9280a700e42238dc701de014c6e6844d1b8a17dc48640539b9a111c6e38615089a371402c8dcb1046208475c8d3d108e10dc6b7805309f903be01c80591b9613fc282818b00b2372c281850501de37520c5cb891b25040e02c81a11b9503c66fc843681df0cf46c9405981de01646ea40ef820603c42288cfd1b9a09446e18bcd115e03bc6a6405981e2114467e810300f237341288dc3089637142fb84451b8e016430a862d104234f421b8509038e06b46c9410381e2130407884bd004903c62a7818b1b8e112467e816b179a063c6a680f10205063e14186808317062c6e2816b0862115c2a08003031e34cc2a9855a831f0d946e6418b9b9a113c67e818b04a2370a0c5c553089e33f42208dc700b2373430a86e70a821ba46ea8dd30bea18b44108d3d086e14246c98d73179905ee6e882831b6105d619b82fe826b0f0c101835f026a1a5c794827482d33cac01241498292069a0a6c597000a14fc2154137976a36aa061cf2b018503e622d84ef08ad00d601a906081930e7467380c880733cac01c8089004900e61bb83750071019e1fb802501f2019c0028e8d09e210ac2b18561005e028c0cb41178eb61c6a088c3d10d31005e074801680fb0fdc03e406787ee019a00dc0cf1055003e00d800e811b3cac088888b0e36045c08880250782222c046865082233fec08841338352078406041278a5e030a091c38b1ecd04462dc811118620022088c1110246107c09340fb8b16164c07d41278a8a0f0436783070f7a0ad43758391073a022465486530cee2f0c22e41238ba6054c08b81a907720f04015841f0186162c09a887f03dd04461e0888b0222151437a87c3037e045c08281230316084c10183d30a8a1b3c04486eb040a2f32091c117022215143e186cf0de61bac04482051a29045e44580148223174c1e0888b06f20f0419282230c9d041616282bf031503de12c83c907d60eba055c12502f61b5c790402f9d0203a4055801502320b2401740ab8ca203a405583710232055407b82bd04ae00c460586951821040e08e80248197004c0cc40bf82fe07046d140af819604440a840ab81562dd483840ab8e0e00247f48f3320c5013631a80670e35012e4278135009900be01784f1000a05740ba8fe900620f0c0aa86431d1a15fc00a8105036a072c7b5402f82323a040258147005e0e940ae802501f202fc057404b82323a0400a83cf01820edc081906301b2087c018804b037a016c06a859302a6072c2948f6b02ba18fc2a280aa82073a04831800101af0dd40f6403582ba00d42058004806b00545ba803100b6031415d815d093e030c26383d103521c6c3ad801f02aa07040bf864303ea00d42d3845f02a6127c0618b750062162c06282bb07a207d401a856103b6026480287790efe1e640938312806b278c6cd402f874a0012000c015018a00bc06c80310772))) (q (q (ReplayFast.packedGroup 6 0xc01d821904360fbc31f826500363c5c7778fa10b161a540b181f9014e0b6c0838900803721543dc801b06c206a201acd510029006600b86811aa200ec00c80930c7e001c153829907a2418200ccf97003a354402e8003007a025c018863f002e00d47dd82790032167c34081c90a921aba01ec01d004a3544011c8ed20c1006e03d83fc80330544087813b02be1d7434b804a80070da401d821b002e1a044c38283007a3dd400c859f03ca008c28381e708ae020400140198076007401280170d0200f4141836906de0d346a88f970062017483088ed00323eec2c881c7003600bc039808a807b00ec00e8025002e1a041538283130e0ce41b4833b06de086c6a8863f000e01742a086eb1eb2180c11a827301fa41841ea859102ad00ee023801d004a00ec0138633008a19b41b483ef002e01742a083db0dd6010c16d834b02ee00f422e8085024609ea01ec36906de007401280171daa121c0278051007a40ca023cd511f2e00ec0138633008a19b41b4836f07de18fc00380170b760f6c0238023019e0b6c1a580530d161ba404d81ab1089014e00e802505ba041c08a806905ae0342023c031003a005c02e82630c0e071c00d80730149011600b86d70dce067c0f386e080770fbc022803b004d01163658e8a80770724303823e804f005c34040138102002a000c01d002600940448000802700540e5801d00ba016c0a980d500e2009400b803107720004029803b0aca04e406084d3023a047c06e80db013202d4013801300fa05741e7881d027a01141ba8ebe80270be4051802b059e004c06185450d1100ee06a801d00ba016c0a983b902320b1404183fd0a521ecc0ae8767003a009400b811f016e026405d80a3005600ec0234071802a00c406a80c503960102032cd4505aa176a02ac565116a02e43394001802a01540009061003a009416282bf023212fc0624055a0c2015403d800080ab18fc018865900aa015c06a80630eb20312031c3b91f8a055202ac1c7002e00c400e802501720f5402a851f0236075406e81d28003005c00a80011ec206e402980310772015c1fe87b110ae38f47208497092a1c9c06a4001837241840008e2d002a06e401883b9003a0174012805301aa054c0d4805b0b66019413e83fd018a05743d888570e4e1c9433184970d7a0ac4715832101b603742898063022219a4093802a80af007402e805a800341841bc81b907a2045c0e3849f003a009402e800100b61794016866301c205644dc854100ae098c28f8bb10ec2031a02bc01d004a00b42f2805d02860074012805d005a08744c381090046181c3018bcd00fe0214137814101b6097c054889c8003045c029803100ae26e400080ad0032022c00a405783820b4202ac01d00ba00940a9805b026600ac297901b0185012636b80ea8063007402e803080873d043754041857e019201ec043009100e67758682805b005c341401d805a02540168e81007203a400e803d008100e6047802c805f06f41ef83dd018a3e5c0a9402d81d200b200ecf2b01d2007401c8079035100762a08fb7003a3a0407481c7005e015c76980e2805f005c0e3807701d203fc6438f0500ad007607483cb1bc602c402a8ecb00e200bc00e8077036d00be79580e9005d015679580e9080e00bc05883cb1bc63acc7958077014203a40598c3b10763c1403a8057024201540a240b3811a1b9428e8017087236bc46840b19d6602c41e5849100ee02ca02bc0770342015a050c3cb0e0e10141f480090796101c2d187190dd203a40a684131fca408475385cf1fc2394c0d7401d9d66378c24880b1024a3c6c00e81730071024e38283ab075a0e641b481ff06290126024811e81230464050815481170464041c2c507fa1ecc4258fa102a901ee162811880e7025c162800b040600d4096406f8192101202cc25d033e06c2029c1bd0029013605c9060806b04a439b813a805b0094016804c803f014c00f871b00a6007c046803480a7007c7b283cb09e500d601c9062805b00bc328401f802e0016016801f000900b601a8005005a07640a582610cd61a02016c005032a06e40164035800a0d341ba837306d200b2002c08d00b2001200dc15f02b204ec09a810e800b02340e3801b000a00ac0ae80c3026a0462016d061046e02340bf81c10036001438380e7018a105c00b868101da04244c38f45004601bc3038379014a00d408c401b811a00b402981c102fe07ec77280c520c20f5405c81d50372006c75480170cc1006e28f856107aa02e40ea8ee503f6278c03783090bd60e7400d406f9b42367415f81e280a71fac740808d00a60c2c043401b92fe006a036c0f300bf0c34340401b90c20e5c1e78229003607945cd402d98621d7c2b0851f00bd00160048091000a037c6a8814e800b002404683f700be10ac002802d006100be012806f00da00e443a802e80db01b4012406f804a13c4036cddb1e1d019e340806d08ad01961dc87370465018e08680ca80c3041407282b9021d017e04690611f2e01ac043906280bb0364012405380a602f4143403b8992151425d80b7027e00ea02cc5e5090a01b42f340558d2e0582029c1b3110a08a425d812f009d00ce15c82030015005e00b8033098212f474081c7004a01e48388041880e0db4012804102a63c7406980e319da20f403d40178982) (ReplayFast.packedGroup 5 0x5c0058001000a03cc13181cd0996017a005c009079e000c00e8025002e0b4c0358369168a002c044807f0026016400d800d1d8e1a842cf86cb0cfa014c1a3401b800601ac2dd801d004a00241e7836905a62d1402c8e5d0bda01742f086d5068e1eac790817d02560e8418b80210d6600a4232400d8012001c00e800d0049004e00e802500fe000c00b80128033001c00a4013902e1a02006c1e5009a0a42005c369009100260098007000600240388369002e002c006806504710036246849308ae08946a2400b8026001c001800900e20da403080170016006412382450036124c68d800d1c76412431184971c8d006e0038003002600240388369047d0066009800700060024038836900c238e402b80148013004c003800300c200740128017000a023403583850d6600240e0817f026e0064005801b19f220f46cd81f50189006e12480be8033005c246878b05aa019c3564013800e000c030801d004a005c0c280128023035402080c4800f00740128017000e00140088241002e03cc131837e8023001c6a880091eaa03041e286f707da044c0dd80031d02071c7da8153018a00ac08c80810262095c2014007804e3a040018663000e06a46a88407069a031406a815d02a6085c0b3870c800f000c00383e91c4e0db436b839300220d0c0bc8816800f001c6ed801d005a000c02e8143003a009474081c700122304016822f00063d1400c86eb0a6e02740ad80c3164a1a5c01540198012007401288c101820f14269802d0792194c74081c70c7e005c02e86950e26214c3a781890132003c7a0842500de03e2007c0031d8d001e6ed801d004a0a4c1948003023200ac01980c4800700b400b800309c600040d2808f07d6001c000801d004a3a040d481bb0182002437b8017005636d40a4818506be04c406a81530102057416783e5065a099c00540078006002400b84e30002023c0608593078a0694740863f000e00641a6800f0d2a180c3898681130e0724427866d046a1c0c3468791013e03dc3a28b510055003e00b8681003614dc001801709c6000404781a51d0218cc33686eb0632227c11781e70c0e13e422e800f01562e0c01f8cd1004203340e380c10e8a00ac126820301220644698401b80060074012801709c6000404783eb034a3a04004809f02b636d40a48185018600ac34b88a48033000c00b84e3080e0002001c01900060074012889b03d9006601d821b006218fc00c8035005e0ee4011859f03ca029c00d8062804700740128d51006200d41dc802f003218fc01e80431e2e008c00d4043803a0094018858b01f623b4085403d806200d41dc802f0032)) (q (ReplayFast.packedGroup 2 0x1437a800e800b00240058007015e001400b800d0062000c008801880270024003801d004a005c0074005800a009a007c055010d0016000859f003e003a000c00b0012001c00e8025002e0004002808d01e6098c0e6800d0d3e34ac1d18037007217ac37681e900290036131806c80170024003801d004a) (ReplayFast.packedGroup 1 0x795801d004a005c00380090002000c026811e80070074012800301ae004a001c0070006023437a8070800300240038003003a009400b800b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25879 : (runProg 6 (evenMask 217) (s25879,get4 s25879 0) p25879).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 43] [12] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h15 h16 h20 h39 h79 h80 h88 h100 h103 h120 h124 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s25879 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z5027,Z883,Z883⟩,⟨(R (R Z1654 u88 88) u128 128),Z6352,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2532 49),(R Z7551 u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4047,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z1127,(R (R Z5242 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1960,Z6533,Z1960,Z1960⟩,(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩,⟨⟨(R u16 Z368 16),Z4396,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1341,Z5675,Z1341,Z1341⟩,⟨Z2191,Z6799,Z2191,Z2191⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z562,Z4815,Z562,Z562⟩,⟨(R u29 Z1473 29),(R Z6056 u88 88),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z7227 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3533⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3793,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z983 u84 84),(R (R Z5071 u15 15) u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1733 u36 36),Z6408,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2613 113),(R Z7612 u116 116),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,(R (R Z4123 u15 15) u79 79),Z267,Z267⟩,⟨Z1169,(R (R Z5278 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u39 Z1998 39),Z6572,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 Z2976 124)⟩,⟨⟨Z406,Z4534,Z406,Z406⟩,⟨Z1368,Z5752,Z1368,Z1368⟩,⟨Z2241,Z6832,Z2241,Z2241⟩,Z3216⟩,⟨⟨(R u16 Z583 16),Z4889,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1492 93),Z6120,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2364 109),(R Z7332 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3857,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1001 20),Z5146,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1846 100),(R Z6450 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2742,(R (R Z7666 u88 88) u128 128),Z2742,Z2742⟩⟩,⟨⟨Z291,(R (R Z4198 u15 15) u79 79),Z291,Z291⟩,⟨(R u20 Z1207 20),Z5422,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z6630 u116 116),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3018⟩,⟨⟨Z491,Z4703,Z491,Z491⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u124 (R u100 Z2276 100) 124),(R (R Z6976 u88 88) u116 116),(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3320⟩,⟨⟨(R Z617 u80 80),(R (R Z4922 u15 15) u79 79),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),Z6182,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2452,(R Z7500 u128 128),Z2452,Z2452⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1083 93),(R (R Z5220 u15 15) u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),(R Z6480 u88 88),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2785,Z7810,Z2785,Z2785⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R (R Z4236 u15 15) u79 79),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1307,Z5541,Z1307,Z1307⟩,⟨Z2152,Z6678,Z2152,Z2152⟩,Z3044⟩,⟨⟨Z512,Z4763,Z512,Z512⟩,⟨(R u20 Z1430 20),(R Z6006 u116 116),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u109 Z2313 109),Z7100,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩,⟨⟨(R u16 Z789 16),Z4968,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1557 29),Z6242,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2511 113),Z7523,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3738,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z927,Z5046,Z927,Z927⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6362,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2556 113),(R Z7566 u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z4056 u15 15) u79 79),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1141,(R (R Z5249 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1971,Z6540,Z1971,Z1971⟩,(R u113 Z2921 113)⟩,⟨⟨Z372,Z4450,Z372,Z372⟩,⟨Z1347,Z5720,Z1347,Z1347⟩,⟨Z2209,(R Z6806 u88 88),Z2209,Z2209⟩,Z3169⟩,⟨⟨(R u16 Z566 16),Z4833,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1478 29),Z6070,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2334 45),Z7241,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,Z5097,Z988,Z988⟩,⟨(R u100 Z1749 100),Z6416,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u113 Z2617 113),(R Z7633 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z275,Z4138,Z275,Z275⟩,⟨Z1192,(R (R Z5284 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u39 Z2032 39),Z6582,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z441 65),Z4599,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1381,Z5810,Z1381,Z1381⟩,⟨Z2249,(R Z6868 u128 128),Z2249,Z2249⟩,Z3237⟩,⟨⟨Z599,(R (R Z4904 u15 15) u79 79),Z599,Z599⟩,⟨(R u93 Z1496 93),Z6128,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R Z7341 u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3873,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1005 20),Z5181,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1853 100),(R Z6458 u88 88),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u120 Z2763 120),(R (R (R Z7677 u88 88) u116 116) u128 128),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z296,(R (R Z4206 u15 15) u79 79),Z296,Z296⟩,⟨Z1215,Z5458,Z1215,Z1215⟩,⟨(R u109 Z2110 109),Z6644,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z498,Z4737,Z498,Z498⟩,⟨Z1411,Z5986,Z1411,Z1411⟩,⟨(R u124 (R u100 Z2282 100) 124),Z7054,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3326⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4926 u15 15) u79 79),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1528 93),Z6196,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2456,(R Z7504 u88 88),Z2456,Z2456⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3983 u15 15) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R (R Z5224 u15 15) u79 79),Z1101,Z1101⟩,⟨Z1925,(R Z6488 u88 88),Z1925,Z1925⟩,⟨(R u120 Z2817 120),Z7825,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z353,Z4314,Z353,Z353⟩,⟨Z1317,Z5567,Z1317,Z1317⟩,⟨Z2159,(R Z6719 u88 88),Z2159,Z2159⟩,(R u124 Z3094 124)⟩,⟨⟨Z536,(R (R Z4770 u15 15) u79 79),Z536,Z536⟩,⟨(R u124 Z1443 124),Z6014,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2317 109),Z7155,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3454⟩,⟨⟨(R u16 Z793 16),Z4980,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1580 93),(R Z6248 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2515 113),(R Z7533 u116 116),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z933 u84 84),(R (R Z5059 u15 15) u79 79),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6378 u116 116),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7572 u88 88) u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4079,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1145 u88 88),(R (R Z5256 u15 15) u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1975,(R Z6548 u116 116),Z1975,Z1975⟩,(R u113 Z2939 113)⟩,⟨⟨Z386,Z4479,Z386,Z386⟩,⟨Z1353,Z5733,Z1353,Z1353⟩,⟨Z2223,Z6815,Z2223,Z2223⟩,Z3182⟩,⟨⟨(R u16 Z572 16),Z4850,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1484 93),Z6084,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2338 45),(R Z7292 u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z993 20),Z5110,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1765,Z6422,Z1765,Z1765⟩,⟨Z2705,(R (R Z7637 u88 88) u116 116),Z2705,Z2705⟩⟩,⟨⟨Z282,Z4167,Z282,Z282⟩,⟨(R Z1197 u88 88),(R (R Z5297 u15 15) u79 79),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2056 u36 36) u56 56),Z6596,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u124 Z2987 124)⟩,⟨⟨Z471,Z4651,Z471,Z471⟩,⟨Z1385,Z5954,Z1385,Z1385⟩,⟨(R (R Z2267 u36 36) u60 60),Z6918,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,(R Z3261 u128 128)⟩,⟨⟨Z606,Z4909,Z606,Z606⟩,⟨Z1500,(R Z6146 u116 116),Z1500,Z1500⟩,⟨(R u45 Z2394 45),(R Z7489 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3614⟩⟩,⟨⟨⟨Z87,Z3877,Z87,Z87⟩,⟨(R u20 Z1009 20),(R (R Z5208 u15 15) u79 79),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R u100 Z1862 100),(R Z6465 u88 88),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u120 Z2772 120),(R Z7706 u116 116),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z300,(R (R Z4211 u15 15) u79 79),Z300,Z300⟩,⟨(R u29 Z1266 29),Z5480,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2122 109),(R Z6658 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3032 124)⟩,⟨⟨Z502,Z4744,Z502,Z502⟩,⟨(R u20 Z1415 20),Z5992,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u124 Z2287 124),Z7085,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3339⟩,⟨⟨Z714,(R (R Z4932 u15 15) u79 79),Z714,Z714⟩,⟨(R u93 Z1532 93),Z6208,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z7508 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1111,(R (R Z5230 u15 15) u79 79),Z1111,Z1111⟩,⟨Z1943,Z6502,Z1943,Z1943⟩,⟨Z2828,Z7844,Z2828,Z2828⟩⟩,⟨⟨Z360,Z4327,Z360,Z360⟩,⟨Z1327,Z5599,Z1327,Z1327⟩,⟨Z2182,Z6745,Z2182,Z2182⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z546,(R (R Z4775 u15 15) u79 79),Z546,Z546⟩,⟨Z1451,Z6022,Z1451,Z1451⟩,⟨(R u109 Z2321 109),Z7206,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3470⟩,⟨⟨(R u16 Z797 16),Z4997,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1592 93),Z6264,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2522,Z7539,Z2522,Z2522⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3763,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z979,(R (R Z5064 u15 15) u79 79),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6401 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2588 49),(R Z7582 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,⟨Z1151,(R (R Z5262 u15 15) u79 79),Z1151,Z1151⟩,⟨(R u39 Z1984 39),Z6556,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R Z2967 u60 60)⟩,⟨⟨(R Z402 u88 88),Z4519,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1357,Z5741,Z1357,Z1357⟩,⟨Z2237,(R Z6822 u88 88),Z2237,Z2237⟩,(R Z3207 u128 128)⟩,⟨⟨(R u16 Z577 16),Z4858,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1488 93),Z6108,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2360 109),Z7313,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3850,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z997 20),Z5133,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1799 100),Z6432,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2719 113),(R (R Z7642 u88 88) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z287,Z4186,Z287,Z287⟩,⟨(R u20 Z1202 20),(R (R Z5305 u15 15) u79 79),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 Z2070 120),(R Z6608 u116 116),(R u120 Z2070 120),(R u120 Z2070 120)⟩,Z2991⟩,⟨⟨Z481,Z4671,Z481,Z481⟩,⟨Z1394,Z5964,Z1394,Z1394⟩,⟨Z2272,(R Z6971 u88 88),Z2272,Z2272⟩,Z3274⟩,⟨⟨(R Z613 u80 80),Z4915,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1504 29),Z6154,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z7494,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3881,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),(R (R Z5213 u15 15) u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z6472 u88 88) u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u120 Z2776 120),(R Z7735 u116 116),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4227 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨(R u93 Z1292 93),Z5516,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2139,(R Z6668 u116 116),Z2139,Z2139⟩,Z3037⟩,⟨⟨Z507,Z4750,Z507,Z507⟩,⟨(R u20 Z1421 20),Z5998,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R u45 Z2301 45),Z7091,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3375⟩,⟨⟨(R Z720 u80 80),Z4957,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1536 93),Z6218,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2506 113),Z7513,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4023,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1118,(R (R Z5236 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1948,(R Z6512 u116 116),Z1948,Z1948⟩,(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,⟨⟨(R u16 Z364 16),Z4350,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1332,Z5645,Z1332,Z1332⟩,⟨Z2186,(R Z6767 u88 88),Z2186,Z2186⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z558,(R (R Z4782 u15 15) u79 79),Z558,Z558⟩,⟨(R Z1460 u84 84),Z6046,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2325 109),(R Z7214 u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3527⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5010,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1623 16),Z6274,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2526 49),Z7544,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3733,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z894 20),Z5036,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6353 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2553 113),(R Z7553 u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z178,Z4050,Z178,Z178⟩,⟨Z1131,(R (R Z5245 u15 15) u79 79),Z1131,Z1131⟩,⟨Z1966,Z6534,Z1966,Z1966⟩,(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z369,Z4426,Z369,Z369⟩,⟨Z1343,Z5688,Z1343,Z1343⟩,⟨Z2197,(R Z6800 u116 116),Z2197,Z2197⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z563 u79 79),Z4817,(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1474 29),Z6062,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2331 45),(R (R Z7232 u88 88) u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3794,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z984 u84 84),(R (R Z5072 u15 15) u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1734 u36 36),Z6410,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2614 113),(R Z7617 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z268,(R (R Z4124 u15 15) u79 79),Z268,Z268⟩,⟨Z1170,(R (R Z5279 u15 15) u79 79),Z1170,Z1170⟩,⟨(R u39 Z1999 39),Z6573,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2978⟩,⟨⟨(R u1 Z408 1),Z4547,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,Z5797,Z1369,Z1369⟩,⟨Z2242,(R Z6833 u116 116),Z2242,Z2242⟩,Z3232⟩,⟨⟨(R u16 Z584 16),Z4896,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1493 93),(R Z6122 u88 88),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),(R (R Z7337 u88 88) u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1002 20),Z5147,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u100 Z1848 100),(R Z6452 u88 88),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2754,(R (R Z7667 u88 88) u116 116),Z2754,Z2754⟩⟩,⟨⟨Z293,(R (R Z4199 u15 15) u79 79),Z293,Z293⟩,⟨Z1209,Z5426,Z1209,Z1209⟩,⟨(R u120 Z2076 120),(R Z6632 u116 116),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R Z3020 u60 60)⟩,⟨⟨Z492,Z4707,Z492,Z492⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨(R u100 Z2277 100),(R Z6980 u88 88),(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3323⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4923 u15 15) u79 79),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1509 29),(R Z6186 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u16 Z2453 16),(R Z7501 u88 88),(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1091,(R (R Z5221 u15 15) u79 79),Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R Z6482 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2787,(R Z7811 u128 128),Z2787,Z2787⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R Z4246 u15 15) u79 79),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1309,Z5552,Z1309,Z1309⟩,⟨Z2156,Z6680,Z2156,Z2156⟩,Z3051⟩,⟨⟨Z522,Z4766,Z522,Z522⟩,⟨(R Z1436 u60 60),(R Z6008 u116 116),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2314 109),(R Z7111 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3430⟩,⟨⟨(R u16 Z790 16),Z4970,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1564 29),Z6244,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2512 113),Z7524,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z930 u84 84),Z5049,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6366,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7567 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4062,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1142 u88 88),(R (R Z5251 u15 15) u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1972,Z6541,Z1972,Z1972⟩,(R u113 Z2927 113)⟩,⟨⟨(R u16 Z373 16),Z4451,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1348,Z5723,Z1348,Z1348⟩,⟨Z2210,Z6807,Z2210,Z2210⟩,Z3179⟩,⟨⟨Z567,Z4836,Z567,Z567⟩,⟨(R u29 Z1479 29),(R Z6078 u116 116),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2335 45),(R Z7277 u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3808,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z990 20),Z5100,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u100 Z1751 100),Z6418,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2626 u116 116),(R Z7634 u88 88),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z276,Z4146,Z276,Z276⟩,⟨Z1193,(R (R Z5292 u15 15) u79 79),Z1193,Z1193⟩,⟨(R u39 Z2034 39),Z6584,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z447 65),Z4603,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1382,Z5846,Z1382,Z1382⟩,⟨Z2255,(R (R Z6873 u116 116) u128 128),Z2255,Z2255⟩,(R Z3258 u128 128)⟩,⟨⟨Z600,Z4906,Z600,Z600⟩,⟨(R u93 Z1497 93),Z6130,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7342 u88 88) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1006 20),Z5182,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1855 100),(R Z6460 u88 88),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u120 Z2764 120),(R Z7680 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z297,(R (R Z4207 u15 15) u79 79),Z297,Z297⟩,⟨(R u20 Z1218 20),Z5459,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),(R Z6649 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 Z3029 124)⟩,⟨⟨Z499,Z4739,Z499,Z499⟩,⟨Z1412,Z5988,Z1412,Z1412⟩,⟨(R u100 Z2283 100),Z7082,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3328⟩,⟨⟨Z671,(R (R Z4928 u15 15) u79 79),Z671,Z671⟩,⟨(R u93 Z1529 93),Z6200,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2483 u80 80),(R Z7505 u88 88),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3984 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R (R Z5226 u15 15) u79 79),Z1102,Z1102⟩,⟨Z1936,(R (R Z6489 u88 88) u128 128),Z1936,Z1936⟩,⟨(R u120 Z2818 120),(R Z7826 u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u16 Z355 16),Z4318,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1321,Z5572,Z1321,Z1321⟩,⟨Z2161,Z6723,Z2161,Z2161⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩,⟨⟨(R Z537 u15 15),(R (R Z4771 u15 15) u79 79),(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1445,Z6016,Z1445,Z1445⟩,⟨(R u109 Z2318 109),Z7165,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3455⟩,⟨⟨(R u16 Z794 16),Z4986,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u93 Z1581 93),Z6252,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2516 113),Z7534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z934,(R (R Z5060 u15 15) u79 79),Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6380 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2577 49),(R Z7575 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4087,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5257 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1976,Z6550,Z1976,Z1976⟩,Z2942⟩,⟨⟨Z392,Z4494,Z392,Z392⟩,⟨Z1354,Z5736,Z1354,Z1354⟩,⟨Z2224,(R Z6817 u128 128),Z2224,Z2224⟩,Z3183⟩,⟨⟨Z574,Z4852,Z574,Z574⟩,⟨(R u93 Z1485 93),Z6086,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2339 45),(R Z7308 u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3843,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z994 20),Z5122,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u39 Z1782 39),(R Z6426 u116 116),(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2708 113),(R Z7638 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z284,Z4168,Z284,Z284⟩,⟨(R Z1198 u88 88),(R (R Z5298 u15 15) u79 79),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u100 Z2067 100),Z6601,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 Z2988 124)⟩,⟨⟨Z472,Z4652,Z472,Z472⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6947 u88 88),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3263⟩,⟨⟨Z607,Z4910,Z607,Z607⟩,⟨(R u29 Z1501 29),(R Z6148 u116 116),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z7490,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3615⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,⟨(R u20 Z1010 20),(R (R Z5209 u15 15) u79 79),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6466 u88 88),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R u120 Z2773 120),(R Z7712 u116 116),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4212 u15 15) u79 79),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u93 Z1281 93),Z5489,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2128 109),(R Z6660 u116 116),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3033 124)⟩,⟨⟨Z503,Z4745,Z503,Z503⟩,⟨Z1416,Z5993,Z1416,Z1416⟩,⟨(R u124 (R u100 Z2288 100) 124),Z7086,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3351⟩,⟨⟨Z715,(R (R Z4935 u15 15) u79 79),Z715,Z715⟩,⟨(R u93 Z1533 93),(R Z6210 u116 116),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2492 49),(R Z7509 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4007,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R Z5233 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1945,Z6504,Z1945,Z1945⟩,⟨Z2831,Z7846,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z361 16),Z4334,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1328,Z5602,Z1328,Z1328⟩,⟨Z2183,Z6750,Z2183,Z2183⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩,⟨⟨Z547,(R (R Z4777 u15 15) u79 79),Z547,Z547⟩,⟨(R u124 Z1452 124),Z6024,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2322 109),Z7207,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3496⟩,⟨⟨(R u16 (R Z798 u15 15) 16),Z5003,(R u16 (R Z798 u15 15) 16),(R u16 (R Z798 u15 15) 16)⟩,⟨(R u93 Z1594 93),Z6268,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z7540 u116 116),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z980,(R (R Z5066 u15 15) u79 79),Z980,Z980⟩,⟨Z1712,(R Z6402 u88 88),Z1712,Z1712⟩,⟨(R u49 Z2589 49),Z7588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z261,Z4114,Z261,Z261⟩,⟨Z1154,(R (R Z5263 u15 15) u79 79),Z1154,Z1154⟩,⟨(R u39 Z1987 39),Z6560,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R Z2970 u60 60)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4526,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1358,Z5742,Z1358,Z1358⟩,⟨Z2238,(R (R Z6823 u88 88) u116 116),Z2238,Z2238⟩,(R Z3208 u128 128)⟩,⟨⟨(R u16 Z578 16),Z4869,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 Z1489 93),Z6114,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2361 109),(R Z7320 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z998 20),Z5141,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1800 100),Z6434,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2720 113),(R (R Z7654 u88 88) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z288,(R (R Z4194 u15 15) u79 79),Z288,Z288⟩,⟨Z1203,(R (R Z5306 u15 15) u79 79),Z1203,Z1203⟩,⟨(R u120 Z2072 120),Z6610,(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z2997⟩,⟨⟨Z486,Z4675,Z486,Z486⟩,⟨Z1395,Z5966,Z1395,Z1395⟩,⟨(R u100 Z2273 100),(R Z6972 u88 88),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3280⟩,⟨⟨(R Z614 u80 80),Z4916,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1505 29),Z6156,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z7495 u116 116),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3882,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),(R (R Z5215 u15 15) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z6474 u88 88),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2777,(R Z7740 u128 128),Z2777,Z2777⟩⟩,⟨⟨Z329,(R (R Z4231 u15 15) u79 79),Z329,Z329⟩,⟨(R u93 Z1293 93),Z5521,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2144,(R (R Z6672 u116 116) u128 128),Z2144,Z2144⟩,Z3038⟩,⟨⟨Z508,(R (R Z4751 u15 15) u79 79),Z508,Z508⟩,⟨(R u20 Z1424 20),Z6000,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2308 45),Z7093,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3382⟩,⟨⟨(R Z721 u80 80),Z4961,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,Z6224,Z1553,Z1553⟩,⟨(R u113 Z2507 113),Z7514,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3675⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4027,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1119,(R (R Z5238 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1949,Z6514,Z1949,Z1949⟩,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z365,Z4351,Z365,Z365⟩,⟨Z1333,Z5646,Z1333,Z1333⟩,⟨Z2187,Z6793,Z2187,Z2187⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R Z559 u79 79),(R (R Z4783 u15 15) u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u29 Z1470 29),Z6050,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2326 109),(R Z7215 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3528⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5011,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1625 16),Z6284,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2528 49),(R Z7545 u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,Z5037,Z908,Z908⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6354 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2554 113),(R (R Z7556 u116 116) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4054 u15 15) u79 79),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1138,(R (R Z5246 u15 15) u79 79),Z1138,Z1138⟩,⟨Z1967,Z6536,Z1967,Z1967⟩,(R u49 Z2895 49)⟩,⟨⟨(R u16 Z370 16),Z4435,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1344,Z5701,Z1344,Z1344⟩,⟨Z2198,Z6803,Z2198,Z2198⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z564 u79 79),Z4821,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1475 29),Z6066,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),(R Z7235 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3795,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z985 u84 84),Z5091,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1735 u36 36),Z6412,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2615 113),(R (R Z7622 u116 116) u128 128),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,Z4130,Z269,Z269⟩,⟨Z1172,(R (R Z5280 u15 15) u79 79),Z1172,Z1172⟩,⟨(R u39 Z2001 39),(R Z6578 u116 116),(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2979⟩,⟨⟨(R u65 Z434 65),Z4551,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨Z2243,(R Z6857 u116 116),Z2243,Z2243⟩,Z3234⟩,⟨⟨Z593,Z4897,Z593,Z593⟩,⟨(R u93 Z1494 93),(R Z6124 u88 88),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2381,(R Z7338 u88 88),Z2381,Z2381⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z1003 20),Z5160,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨(R u100 Z1849 100),(R Z6454 u88 88),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2757 u56 56),(R (R Z7672 u88 88) u128 128),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z294,(R (R Z4202 u15 15) u79 79),Z294,Z294⟩,⟨(R u20 Z1212 20),Z5432,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2083,Z6634,Z2083,Z2083⟩,(R Z3023 u60 60)⟩,⟨⟨Z496,Z4733,Z496,Z496⟩,⟨Z1409,(R Z5982 u88 88),Z1409,Z1409⟩,⟨(R u124 Z2278 124),Z7029,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3324⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4924 u15 15) u79 79),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1510 29),(R Z6188 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u16 Z2454 16),(R Z7502 u88 88),(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3888,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R (R Z5222 u15 15) u79 79),Z1095,Z1095⟩,⟨(R Z1920 u103 103),(R Z6484 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u39 Z2807 39),(R Z7816 u128 128),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z4247 u15 15) u79 79),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1310,Z5553,Z1310,Z1310⟩,⟨Z2157,Z6682,Z2157,Z2157⟩,(R u124 Z3082 124)⟩,⟨⟨(R Z533 u15 15),Z4767,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨Z1440,Z6010,Z1440,Z1440⟩,⟨(R u109 Z2315 109),(R Z7115 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3451⟩,⟨⟨(R u16 Z791 16),Z4977,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R u29 Z1566 29),(R Z6245 u88 88),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2513 113),Z7531,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z931 u84 84),Z5056,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6368,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7570 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z4070,Z194,Z194⟩,⟨(R Z1143 u88 88),(R (R Z5252 u15 15) u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1973,Z6544,Z1973,Z1973⟩,(R u113 Z2928 113)⟩,⟨⟨Z380,Z4462,Z380,Z380⟩,⟨Z1349,Z5724,Z1349,Z1349⟩,⟨Z2211,Z6811,Z2211,Z2211⟩,Z3180⟩,⟨⟨Z569,Z4837,Z569,Z569⟩,⟨(R u29 Z1480 29),(R Z6080 u116 116),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2336 45),(R Z7280 u116 116),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3817,Z35,Z35⟩,⟨(R u20 Z991 20),Z5101,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1755,Z6420,Z1755,Z1755⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R Z7635 u88 88),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨Z277,Z4147,Z277,Z277⟩,⟨(R Z1195 u88 88),(R (R Z5293 u15 15) u79 79),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z2039 39),Z6588,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z2985 124)⟩,⟨⟨Z455,Z4615,Z455,Z455⟩,⟨Z1383,Z5862,Z1383,Z1383⟩,⟨(R (R Z2263 u36 36) u60 60),Z6876,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,(R Z3259 u128 128)⟩,⟨⟨Z601,Z4907,Z601,Z601⟩,⟨(R u93 Z1498 93),Z6132,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),Z7378,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3875,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z1007 20),Z5185,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u100 Z1857 100),(R Z6462 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2769,(R (R Z7687 u88 88) u128 128),Z2769,Z2769⟩⟩,⟨⟨Z298,(R (R Z4209 u15 15) u79 79),Z298,Z298⟩,⟨Z1254,Z5463,Z1254,Z1254⟩,⟨(R u109 Z2116 109),(R Z6654 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 Z3030 124)⟩,⟨⟨Z500,Z4740,Z500,Z500⟩,⟨Z1413,Z5989,Z1413,Z1413⟩,⟨(R u124 Z2284 124),(R Z7083 u88 88),(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3335⟩,⟨⟨(R u16 Z682 16),(R (R Z4930 u15 15) u79 79),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1530 93),Z6202,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2484 u80 80) u128 128),(R (R Z7506 u88 88) u116 116),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3991,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1107,(R (R Z5228 u15 15) u79 79),Z1107,Z1107⟩,⟨Z1937,Z6496,Z1937,Z1937⟩,⟨(R u120 Z2820 120),(R Z7831 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z356,Z4319,Z356,Z356⟩,⟨Z1322,Z5580,Z1322,Z1322⟩,⟨Z2162,(R Z6736 u88 88),Z2162,Z2162⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨Z541,(R (R Z4772 u15 15) u79 79),Z541,Z541⟩,⟨(R u124 Z1446 124),Z6018,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2319 109),Z7202,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3456⟩,⟨⟨(R u16 Z795 16),Z4989,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1583 93),Z6256,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2517 113),Z7535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3761,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,(R (R Z5061 u15 15) u79 79),Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6382,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7576 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4094,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1147 u88 88),(R (R Z5259 u15 15) u79 79),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1982 39),Z6552,(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2946⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4506,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z5737,Z1355,Z1355⟩,⟨Z2235,(R Z6818 u88 88),Z2235,Z2235⟩,(R Z3205 u128 128)⟩,⟨⟨Z575,Z4854,Z575,Z575⟩,⟨(R u93 Z1486 93),Z6088,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2358 109),Z7311,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z995 20),Z5125,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R u39 Z1783 39),(R Z6428 u116 116),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2713 113),(R Z7640 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4170,Z285,Z285⟩,⟨(R Z1199 u88 88),(R (R Z5301 u15 15) u79 79),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6604,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,Z2989⟩,⟨⟨Z475,Z4654,Z475,Z475⟩,⟨Z1391,Z5960,Z1391,Z1391⟩,⟨(R u100 Z2270 100),Z6948,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3267⟩,⟨⟨Z611,Z4912,Z611,Z611⟩,⟨(R u29 Z1502 29),Z6150,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z7492,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3879,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1011 20),(R (R Z5210 u15 15) u79 79),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R u100 Z1866 100),(R Z6468 u88 88),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u120 Z2774 120),Z7725,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z4219 u15 15) u79 79),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨(R u93 Z1286 93),Z5501,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2133,(R Z6662 u116 116),Z2133,Z2133⟩,(R u124 Z3034 124)⟩,⟨⟨Z504,Z4746,Z504,Z504⟩,⟨(R u20 Z1418 20),Z5994,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2297 45),Z7088,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3352⟩,⟨⟨(R Z718 u80 80),(R (R Z4936 u15 15) u79 79),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R Z6212 u116 116),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2496 49),(R Z7510 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3671⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,⟨Z1116,(R (R Z5234 u15 15) u79 79),Z1116,Z1116⟩,⟨Z1946,Z6508,Z1946,Z1946⟩,(R Z2839 u103 103)⟩,⟨⟨(R u16 Z362 16),Z4336,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1329,Z5603,Z1329,Z1329⟩,⟨Z2184,Z6753,Z2184,Z2184⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩,⟨⟨Z548,(R (R Z4778 u15 15) u79 79),Z548,Z548⟩,⟨(R u124 Z1455 124),Z6030,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2323 109),(R Z7209 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3508⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5006,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u79 79),(R Z6270 u116 116),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u49 Z2524 49),Z7542,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z981,(R (R Z5067 u15 15) u79 79),Z981,Z981⟩,⟨Z1729,(R Z6404 u88 88),Z1729,Z1729⟩,⟨(R u49 Z2591 49),(R Z7606 u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z262,Z4115,Z262,Z262⟩,⟨Z1155,(R (R Z5266 u15 15) u79 79),Z1155,Z1155⟩,⟨(R u39 Z1989 39),Z6564,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z2973 124)⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4527,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1359,Z5745,Z1359,Z1359⟩,⟨Z2239,(R Z6826 u88 88),Z2239,Z2239⟩,Z3209⟩,⟨⟨Z581,Z4871,Z581,Z581⟩,⟨(R u93 Z1490 93),Z6116,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z7321,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3855,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z999 20),Z5142,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1817 u103 103),Z6436,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z7659 u88 88) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z289,(R (R Z4195 u15 15) u79 79),Z289,Z289⟩,⟨Z1204,(R (R Z5312 u15 15) u79 79),Z1204,Z1204⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6620,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z2999⟩,⟨⟨Z488,Z4687,Z488,Z488⟩,⟨Z1396,Z5968,Z1396,Z1396⟩,⟨(R u124 Z2274 124),(R Z6974 u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3285 u56 56) u60 60)⟩,⟨⟨Z615,Z4919,Z615,Z615⟩,⟨(R u29 Z1506 29),Z6164,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,Z7497,Z2435,Z2435⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3883,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),(R (R Z5216 u15 15) u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z6476 u88 88),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2778,Z7761,Z2778,Z2778⟩⟩,⟨⟨Z332,(R (R Z4234 u15 15) u79 79),Z332,Z332⟩,⟨(R u93 Z1299 93),Z5527,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,Z6674,Z2150,Z2150⟩,Z3042⟩,⟨⟨Z509,Z4753,Z509,Z509⟩,⟨Z1425,Z6001,Z1425,Z1425⟩,⟨(R u45 Z2310 45),(R Z7095 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3413⟩,⟨⟨Z722,Z4964,Z722,Z722⟩,⟨(R u29 Z1554 29),Z6238,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2508 113),(R Z7516 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3677⟩⟩,⟨⟨⟨Z172,Z4031,Z172,Z172⟩,⟨Z1120,(R (R Z5240 u15 15) u79 79),Z1120,Z1120⟩,⟨Z1950,Z6516,Z1950,Z1950⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z366,Z4366,Z366,Z366⟩,⟨Z1335,Z5658,Z1335,Z1335⟩,⟨Z2188,(R Z6794 u88 88),Z2188,Z2188⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R Z560 u79 79),Z4802,(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1471 29),Z6052,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z7224,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1628,Z6288,Z1628,Z1628⟩,⟨(R u49 Z2529 49),(R Z7546 u116 116),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z926,Z5045,Z926,Z926⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6356 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2555 113),Z7559,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4055 u15 15) u79 79),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1140,(R (R Z5247 u15 15) u79 79),Z1140,Z1140⟩,⟨Z1969,Z6538,Z1969,Z1969⟩,(R u49 Z2907 49)⟩,⟨⟨(R u16 Z371 16),Z4447,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1345,Z5718,Z1345,Z1345⟩,⟨Z2199,(R Z6805 u128 128),Z2199,Z2199⟩,Z3158⟩,⟨⟨Z565,Z4831,Z565,Z565⟩,⟨(R u29 Z1477 29),Z6068,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2333 45),(R (R Z7237 u88 88) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z986 u84 84),Z5093,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1736 u36 36),Z6414,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2616 113),Z7625,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z4134,Z270,Z270⟩,⟨Z1187,(R (R Z5283 u15 15) u79 79),Z1187,Z1187⟩,⟨Z2030,(R Z6580 u116 116),Z2030,Z2030⟩,Z2982⟩,⟨⟨(R u65 Z440 65),Z4595,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1380,Z5801,Z1380,Z1380⟩,⟨Z2246,(R Z6863 u116 116),Z2246,Z2246⟩,Z3235⟩,⟨⟨Z594,Z4903,Z594,Z594⟩,⟨(R u93 Z1495 93),Z6126,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R Z7340 u88 88),Z2382,Z2382⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z1004 20),Z5173,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1851 100),(R Z6456 u88 88),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 Z2762 120),(R (R Z7674 u88 88) u116 116),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z295,(R (R Z4203 u15 15) u79 79),Z295,Z295⟩,⟨(R u20 Z1213 20),Z5438,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),Z6636,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3026 124)⟩,⟨⟨Z497,(R (R Z4734 u15 15) u79 79),Z497,Z497⟩,⟨Z1410,(R Z5984 u88 88),Z1410,Z1410⟩,⟨(R u124 Z2280 124),Z7039,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3325⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4925 u15 15) u79 79),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1527 93),Z6192,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u16 Z2455 16),(R Z7503 u88 88),(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3981 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1096,(R (R Z5223 u15 15) u79 79),Z1096,Z1096⟩,⟨Z1924,(R Z6486 u88 88),Z1924,Z1924⟩,⟨(R u120 Z2815 120),(R (R Z7822 u116 116) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4251 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1315,Z5554,Z1315,Z1315⟩,⟨Z2158,Z6684,Z2158,Z2158⟩,(R u124 Z3088 124)⟩,⟨⟨(R Z534 u15 15),(R (R Z4769 u15 15) u79 79),(R Z534 u15 15),(R Z534 u15 15)⟩,⟨Z1442,Z6012,Z1442,Z1442⟩,⟨(R u109 Z2316 109),Z7145,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3452⟩,⟨⟨(R u16 Z792 16),Z4978,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u29 Z1568 29),(R Z6246 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z932 u84 84),(R (R Z5058 u15 15) u79 79),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6374,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R Z7571 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z4078,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1144 u88 88),(R (R Z5253 u15 15) u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1974,(R Z6546 u116 116),Z1974,Z1974⟩,(R u113 Z2934 113)⟩,⟨⟨Z383,Z4467,Z383,Z383⟩,⟨Z1350,Z5732,Z1350,Z1350⟩,⟨Z2212,(R Z6812 u116 116),Z2212,Z2212⟩,Z3181⟩,⟨⟨(R u16 Z570 16),Z4844,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u29 Z1483 29),Z6082,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2337 45),Z7285,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3823,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z992 20),Z5104,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1763,Z6421,Z1763,Z1763⟩,⟨(R u49 Z2682 49),(R Z7636 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z281,Z4164,Z281,Z281⟩,⟨(R Z1196 u88 88),(R (R Z5296 u15 15) u79 79),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2045,Z6592,Z2045,Z2045⟩,(R u124 Z2986 124)⟩,⟨⟨Z459,Z4619,Z459,Z459⟩,⟨Z1384,Z5868,Z1384,Z1384⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6905 u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,(R Z3260 u128 128)⟩,⟨⟨Z605,Z4908,Z605,Z605⟩,⟨(R u93 Z1499 93),Z6136,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z7390,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3876,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1008 20),Z5192,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1859 100),(R Z6464 u88 88),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u120 Z2771 120),Z7688,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z299,(R (R Z4210 u15 15) u79 79),Z299,Z299⟩,⟨(R u29 Z1255 29),Z5476,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2121 109),(R Z6656 u116 116),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3031 124)⟩,⟨⟨Z501,Z4742,Z501,Z501⟩,⟨Z1414,Z5990,Z1414,Z1414⟩,⟨(R u124 (R u100 Z2285 100) 124),Z7084,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3337⟩,⟨⟨Z696,(R (R Z4931 u15 15) u79 79),Z696,Z696⟩,⟨(R u93 Z1531 93),Z6204,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z7507 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3999,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1108,(R (R Z5229 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1940,Z6500,Z1940,Z1940⟩,⟨(R u120 Z2822 120),(R Z7835 u116 116),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u16 Z358 16),Z4326,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1323,Z5593,Z1323,Z1323⟩,⟨Z2176,Z6741,Z2176,Z2176⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨Z542,(R (R Z4773 u15 15) u79 79),Z542,Z542⟩,⟨(R u124 Z1449 124),Z6020,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2320 109),(R Z7203 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3458⟩,⟨⟨(R u16 Z796 16),Z4990,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1590 93),Z6261,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2521 113),Z7537,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z941 20),(R (R Z5062 u15 15) u79 79),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6386,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7577 u88 88) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z244,Z4096,Z244,Z244⟩,⟨Z1148,(R (R Z5261 u15 15) u79 79),Z1148,Z1148⟩,⟨(R u39 Z1983 39),Z6554,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2965⟩,⟨⟨(R Z401 u80 80),Z4510,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1356,Z5738,Z1356,Z1356⟩,⟨Z2236,(R Z6821 u88 88),Z2236,Z2236⟩,(R Z3206 u128 128)⟩,⟨⟨(R u16 Z576 16),Z4857,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1487 93),Z6102,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2359 109),Z7312,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3848,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z996 20),Z5126,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1789 u36 36),Z6430,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2714 113),(R Z7641 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z286,Z4182,Z286,Z286⟩,⟨Z1200,(R (R Z5302 u15 15) u79 79),Z1200,Z1200⟩,⟨(R u100 Z2069 100),(R Z6606 u116 116),(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z2990⟩,⟨⟨Z478,Z4655,Z478,Z478⟩,⟨Z1392,Z5962,Z1392,Z1392⟩,⟨(R u124 Z2271 124),Z6950,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3268⟩,⟨⟨(R Z612 u80 80),Z4914,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1503 29),Z6152,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2411 109),Z7493,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5211 u15 15) u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z6470 u88 88) u116 116),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u120 Z2775 120),Z7734,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u39 Z319 39),(R (R Z4220 u15 15) u79 79),(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u93 Z1287 93),Z5502,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2136,(R Z6664 u116 116),Z2136,Z2136⟩,(R u124 Z3035 124)⟩,⟨⟨Z506,Z4749,Z506,Z506⟩,⟨Z1419,Z5996,Z1419,Z1419⟩,⟨(R u45 Z2299 45),(R Z7089 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3359⟩,⟨⟨(R Z719 u80 80),Z4952,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1535 93),Z6214,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2505 49),(R (R Z7511 u88 88) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,⟨Z1117,(R (R Z5235 u15 15) u79 79),Z1117,Z1117⟩,⟨Z1947,(R Z6510 u116 116),Z1947,Z1947⟩,(R u120 Z2869 120)⟩,⟨⟨Z363,Z4343,Z363,Z363⟩,⟨Z1330,Z5633,Z1330,Z1330⟩,⟨Z2185,Z6757,Z2185,Z2185⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z554,(R (R Z4779 u15 15) u79 79),Z554,Z554⟩,⟨(R u124 Z1458 124),Z6032,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2324 109),Z7212,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5007,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1606,(R Z6272 u116 116),Z1606,Z1606⟩,⟨(R u49 Z2525 49),Z7543,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,(R (R Z5068 u15 15) u79 79),Z982,Z982⟩,⟨Z1730,Z6406,Z1730,Z1730⟩,⟨(R u113 Z2612 113),(R Z7611 u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,(R (R Z4122 u15 15) u79 79),Z263,Z263⟩,⟨Z1158,(R (R Z5267 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u39 Z1996 39),(R Z6565 u128 128),(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 Z2975 124)⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4531,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1360,Z5746,Z1360,Z1360⟩,⟨Z2240,(R (R Z6828 u88 88) u128 128),Z2240,Z2240⟩,Z3211⟩,⟨⟨(R u16 Z582 16),Z4884,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1491 93),Z6118,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2363 109),(R Z7331 u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3856,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1000 20),Z5143,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1845 100),Z6440,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2734,(R (R Z7661 u88 88) u116 116),Z2734,Z2734⟩⟩,⟨⟨Z290,(R (R Z4196 u15 15) u79 79),Z290,Z290⟩,⟨(R u20 Z1206 20),Z5420,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u100 Z2074 100),Z6624,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3015⟩,⟨⟨Z489,Z4691,Z489,Z489⟩,⟨Z1406,Z5974,Z1406,Z1406⟩,⟨Z2275,(R Z6975 u88 88),Z2275,Z2275⟩,Z3319⟩,⟨⟨(R Z616 u80 80),Z4920,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1507 29),Z6178,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u16 Z2442 16),Z7498,(R u16 Z2442 16),(R u16 Z2442 16)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3884,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1082 93),(R (R Z5217 u15 15) u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6478 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2780,Z7789,Z2780,Z2780⟩⟩,⟨⟨(R Z347 u79 79),(R (R Z4235 u15 15) u79 79),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1304,Z5537,Z1304,Z1304⟩,⟨Z2151,Z6676,Z2151,Z2151⟩,Z3043⟩,⟨⟨Z511,Z4757,Z511,Z511⟩,⟨(R u20 Z1427 20),Z6002,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2312 45),Z7096,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3422⟩,⟨⟨(R u16 Z788 16),Z4965,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u29 Z1555 29),Z6241,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2509 113),Z7522,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3679⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4043,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1121,(R (R Z5241 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1956,Z6524,Z1956,Z1956⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨(R u16 Z367 16),Z4367,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1336,Z5662,Z1336,Z1336⟩,⟨Z2189,Z6798,Z2189,Z2189⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z561 u79 79),Z4804,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 Z1472 29),(R Z6054 u88 88),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,(R Z7226 u128 128),Z2329,Z2329⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5023,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6350,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2530 49),Z7548,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3726⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25879 ok25879)
