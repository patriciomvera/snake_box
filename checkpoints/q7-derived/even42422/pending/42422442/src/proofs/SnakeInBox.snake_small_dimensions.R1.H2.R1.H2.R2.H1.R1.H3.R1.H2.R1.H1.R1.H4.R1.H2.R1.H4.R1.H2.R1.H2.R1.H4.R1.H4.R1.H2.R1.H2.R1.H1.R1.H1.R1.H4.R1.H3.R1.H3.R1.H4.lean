import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s25554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342711) (lf 57349) (lf 57349)) (node (lf 11611234469) (lf 7527091320773662916632) (lf 11611234469) (lf 11611234469)) (node (lf 7718215763) (lf 12080119860) (lf 7718215763) (lf 7718215763)) (node (lf 909359) (lf 1044942872669356044) (lf 909359) (lf 909359))) (node (node (lf 3154370575) (lf 13087506460) (lf 3154370575) (lf 3154370575)) (node (lf 65424633159703) (lf 7895990175650529263644) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106603593) (lf 8265060189303468556360) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 738672807629848598) (lf 2056435) (lf 2056435))) (node (node (lf 118209782210711) (lf 1008906378532118582) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 1144001175226941470) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 140754333728782) (lf 16980353237) (lf 16980353237)) (node (lf 3260685) (lf 9445777892120896274470) (lf 3260685) (lf 3260685))) (node (node (lf 1297071879068287000) (lf 6198808653873847435288) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8486466154191170060422) (lf 963864884029161516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241477) (lf 1071964473856475204) (lf 15638241477) (lf 15638241477)) (node (lf 3260741) (lf 1153052355081388112) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1335443) (lf 3506559) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 109961363914776) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 9298167918430513791028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657903697) (lf 1044925280483049486) (lf 8657903697) (lf 8657903697))) (node (node (lf 46731190542357) (lf 1008895937332641822) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 963856087936139292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509769) (lf 123158993305676) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 9076861016248450646038) (lf 2089087) (lf 2089087))) (node (node (lf 5973155865) (lf 123158389325888) (lf 5973155865) (lf 5973155865)) (node (lf 4362592311) (lf 8264925063722461151272) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1044920335768289302) (lf 15101321431) (lf 15101321431)) (node (lf 3473695) (lf 9076870042139403075640) (lf 3473695) (lf 3473695))) (node (node (lf 8412526040113757855906) (lf 6420178589958019465240) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638012103) (lf 9298167914032467279916) (lf 15638012103) (lf 15638012103)) (node (lf 6912794663) (lf 138003205521488) (lf 6912794663) (lf 6912794663)) (node (lf 3539279) (lf 9445804952201567518828) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1543626759) (lf 107212584779800) (lf 1543626759) (lf 1543626759)) (node (lf 31339638579221) (lf 9298167903037351002136) (lf 31339638579221) (lf 31339638579221)) (node (lf 9002984002601856041108) (lf 123157516910646) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664461493) (lf 1044953867785797646) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99516339626117) (lf 11275624488) (lf 99516339626117) (lf 99516339626117)) (node (lf 833265998702641304) (lf 123155772080156) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608356753915930) (lf 139652339056726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2105473) (lf 8560172045895129923620) (lf 2105473) (lf 2105473))) (node (node (lf 1302683) (lf 963882476215304259) (lf 1302683) (lf 1302683)) (node (lf 4362592313) (lf 7896107275837910876200) (lf 4362592313) (lf 4362592313)) (node (lf 140752589668572) (lf 1062939682415673380) (lf 140752589668572) (lf 140752589668572)) (node (lf 3326247) (lf 9003056050843736145988) (lf 3326247) (lf 3326247))) (node (node (lf 8486322024707295297670) (lf 92369177608216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 900815587818078254) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 1062977065811017832) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3359067))) (node (node (node (lf 1646725) (lf 878288799225069596) (lf 1646725) (lf 1646725)) (node (lf 134702591025301) (lf 7895963154052764991516) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415315) (lf 963886874261880896) (lf 135804250415315) (lf 135804250415315)) (node (lf 13798732086116386258998) (lf 8781532965983954173972) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 84023517546404981246148614) (lf 1144009973803499566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1548467) (lf 783713200876404766) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 85222217662478) (lf 1810525) (lf 1810525)) (node (lf 17249059040) (lf 1153011673150914596) (lf 17249059040) (lf 17249059040))) (node (node (lf 4228112407) (lf 14362894422) (lf 4228112407) (lf 4228112407)) (node (lf 97926681115941660810297348) (lf 9371954888128416448552) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 101165472284728) (lf 1990891) (lf 1990891)) (node (lf 3277113) (lf 9076861042636729712710) (lf 3277113) (lf 3277113))) (node (node (lf 1908905) (lf 7527055291976643887128) (lf 1908905) (lf 1908905)) (node (lf 6376005647) (lf 117659421818926) (lf 6376005647) (lf 6376005647)) (node (lf 139104127639757) (lf 1153052356893474926) (lf 139104127639757) (lf 139104127639757)) (lf 3211625)))) (node (node (node (node (lf 155659) (lf 3375485) (lf 155659) (lf 155659)) (node (lf 15906349229) (lf 9297978751853001097240) (lf 15906349229) (lf 15906349229)) (node (lf 14430134419) (lf 8265042163909842763828) (lf 14430134419) (lf 14430134419)) (node (lf 1144045712696983726) (lf 1108015258624950284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3422724115) (lf 774708756708950046) (lf 3422724115) (lf 3422724115)) (node (lf 105015777091735) (lf 810733699129049116) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106505241) (lf 116561655005256) (lf 48934106505241) (lf 48934106505241)) (node (lf 114852675792889672658419772) (lf 891795194960723990) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 7896026202252887867526) (lf 1144014371850010678) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8389107765) (lf 112160789856286) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 891797948303196180) (lf 16980353181) (lf 16980353181)) (node (lf 3260687) (lf 8781532985775163473976) (lf 3260687) (lf 3260687))) (node (node (lf 352291) (lf 6715317487938654404632) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 1144008871808335916) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 108862053679174) (lf 15906676901) (lf 15906676901)) (node (lf 3227975) (lf 9003056061838852423768) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 878287699444989976) (lf 1409392645) (lf 1409392645)) (node (lf 1433773) (lf 112160387203096) (lf 1433773) (lf 1433773)) (node (lf 134704738771155) (lf 9372080995515052818484) (lf 134704738771155) (lf 134704738771155)) (node (lf 1657395038865129552) (lf 1107975676205760526) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 83418980732527781374738436) (lf 10603749406) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 31339772813353) (lf 1144000075715313692) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307448473) (lf 139651667968076) (lf 119311307448473) (lf 119311307448473)) (node (lf 115457138711704186634616894) (lf 8560036937906308562980) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119307280507029) (lf 138549404860480) (lf 119307280507029) (lf 119307280507029)) (node (lf 4228309039) (lf 8264952085320225423400) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 828752501791981604) (lf 14967038111) (lf 14967038111)) (node (lf 3211553) (lf 8560181070686570725444) (lf 3211553) (lf 3211553))) (node (node (lf 1368103) (lf 7526983234382605828120) (lf 1368103) (lf 1368103)) (node (lf 15638143177) (lf 6715425586424339398702) (lf 15638143177) (lf 15638143177)) (node (lf 15638257831) (lf 138004547862608) (lf 15638257831) (lf 15638257831)) (node (lf 3539285) (lf 9445840982098098176110) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4764917767) (lf 954870333587488792) (lf 4764917767) (lf 4764917767)) (node (lf 64325255864357) (lf 9372080980121890029592) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 139650191573046) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980596) (lf 1108015258624950286) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7822122132367603810436) (lf 94568939257900) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101717040758936) (lf 139648446742556) (lf 101717040758936) (lf 101717040758936)) (node (lf 2056413) (lf 139654889193596) (lf 2056413) (lf 2056413)) (node (lf 8658083937) (lf 8560181053094384680996) (lf 8658083937) (lf 8658083937))) (node (node (lf 1946329101) (lf 1135019269370642508) (lf 1946329101) (lf 1946329101)) (node (lf 1597507) (lf 7822338313941447966760) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 882796796832153638) (lf 827427) (lf 827427)) (node (lf 3457325) (lf 972886377069412422) (lf 3457325) (lf 3457325))) (node (node (lf 57728185999399) (lf 6715389545532692463640) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306960629957) (lf 1008901980485582894) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449976939) (lf 1130537662458789992) (lf 7449976939) (lf 7449976939)) (lf 3490139))) (node (node (node (lf 1646761) (lf 819744752848519196) (lf 1646761) (lf 1646761)) (node (lf 9002857885867424759956) (lf 774704902110019612) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804116164807) (lf 1144030862041055296) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310323415) (lf 9445624759837960749076) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118207768879251) (lf 918833285130903604) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564851) (lf 810734798640676894) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 137999715434510) (lf 6510321693) (lf 6510321693)) (node (lf 3195139) (lf 9003056033251550101540) (lf 3195139) (lf 3195139))) (node (node (lf 999903581552459926) (lf 15033983072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8412634141899923931268) (lf 7895990184446622285868) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990819) (lf 1130533261190987832) (lf 1990819) (lf 1990819)) (node (lf 3506491) (lf 9445840960107865620550) (lf 3506491) (lf 3506491))) (node (node (lf 3154468875) (lf 95667712540696) (lf 3154468875) (lf 3154468875)) (node (lf 12322920488879407054862) (lf 9298167915131978907694) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 139104127393965) (lf 1153059509691744372) (lf 139104127393965) (lf 139104127393965)) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1335429) (lf 1335429)) (node (lf 34637770711055) (lf 954846689523925016) (lf 34637770711055) (lf 34637770711055)) (node (lf 48933972369477) (lf 112162266251316) (lf 48933972369477) (lf 48933972369477)) (node (lf 1144045712696983726) (lf 1071938082556772366) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10134659219) (lf 89620801388574) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 9371756723147742019612) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438565960) (lf 9371954905720602493000) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224719085) (lf 972859988790345750) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 31337759301653) (lf 112155286855744) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685058221) (lf 117658348077086) (lf 12685058221) (lf 12685058221)) (node (lf 8523620447) (lf 1153002877057458196) (lf 8523620447) (lf 8523620447)) (node (lf 3162391) (lf 1071957873766563896) (lf 3162391) (lf 3162391))) (node (node (lf 1400995) (lf 7822122132363240767512) (lf 1400995) (lf 1400995)) (node (lf 57730333745223) (lf 7822338316140471222316) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892455) (lf 1130531063107223622) (lf 1892455) (lf 1892455)) (node (lf 3391821) (lf 9445804941206451241048) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630683653) (lf 756694357796782104) (lf 4630683653) (lf 4630683653)) (node (lf 3691421747) (lf 116558433779736) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771141) (lf 1008906378532094006) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662515) (lf 1071957873766367246) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108257235091) (lf 1135014319085289502) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953542185) (lf 9371846795140289593372) (lf 35737953542185) (lf 35737953542185)) (node (lf 977398781112287384) (lf 9371909876321398472788) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 141304358887647) (lf 828752496758816804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14563877013) (lf 139646432993344) (lf 14563877013) (lf 14563877013)) (node (lf 8523341855) (lf 8264961092519480180776) (lf 8523341855) (lf 8523341855)) (node (lf 6510288977) (lf 891802894427799588) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 1044942872669454404) (lf 3195173) (lf 3195173))) (node (node (lf 30239321546759) (lf 86871619387416) (lf 30239321546759) (lf 30239321546759)) (node (lf 15772262603) (lf 98967723868206) (lf 15772262603) (lf 15772262603)) (node (lf 16577781959) (lf 138005219033168) (lf 16577781959) (lf 16577781959)) (lf 3473751))) (node (node (node (lf 1630343) (lf 1008913529116033048) (lf 1630343) (lf 1630343)) (node (lf 93089501971846011145191444) (lf 711654507326717980) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426781003847) (lf 13422362688) (lf 65426781003847) (lf 65426781003847)) (node (lf 1135041811574325428) (lf 7969732111551181389844) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7822230220957885309060) (lf 954857684640227372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 499739) (lf 8264898036627138740254) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 91269867290636) (lf 2056415) (lf 2056415)) (node (lf 8658067521) (lf 9076689887159191650340) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129237020685) (lf 1008922871206674499) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 9371864816135868874792) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 972868789379727398) (lf 1925349) (lf 1925349)) (node (lf 3506479) (lf 1153030364848586822) (lf 3506479) (lf 3506479))) (node (node (lf 12416524455) (lf 7895981166252251250712) (lf 12416524455) (lf 12416524455)) (node (lf 129757137707210) (lf 7896107279136445759534) (lf 129757137707210) (lf 129757137707210)) (node (lf 1941613) (lf 1071986464089030764) (lf 1941613) (lf 1941613)) (lf 3408225))) (node (node (node (lf 2885787659) (lf 918823944650850332) (lf 2885787659) (lf 2885787659)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 1144031961552699456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1144050111280234678) (lf 1153002877057892372) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 100615582834823) (lf 1008905283517022260) (lf 100615582834823) (lf 100615582834823)) (node (lf 1466539) (lf 100066161770526) (lf 1466539) (lf 1466539)) (node (lf 8389369933) (lf 108862053597198) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 9445795905419894161444) (lf 3293443) (lf 3293443))) (node (node (lf 6509813789) (lf 16912769148) (lf 6509813789) (lf 6509813789)) (node (lf 5839069255) (lf 8264952087519248678956) (lf 5839069255) (lf 5839069255)) (node (lf 7852597349) (lf 1130512371275055172) (lf 7852597349) (lf 7852597349)) (node (lf 3408193) (lf 1071984262045827152) (lf 3408193) (lf 3408193))) (node (node (lf 15772000427) (lf 7379508360984463310872) (lf 15772000427) (lf 15772000427)) (node (lf 663629) (lf 9372080992216517935150) (lf 663629) (lf 663629)) (node (lf 1135037413930401964) (lf 1071938082556772364) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 11142328850567594852366) (lf 1134990677303099416) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 116560312827956) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449944145) (lf 882795691481792526) (lf 7449944145) (lf 7449944145))) (node (node (lf 1220629) (lf 918841536971112478) (lf 1220629) (lf 1220629)) (node (lf 7010591510958326464662) (lf 100066027552796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210438467608) (lf 8265096220299510841420) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9445872513900345131228) (lf 8560262110191096102934) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 48932092846103) (lf 117660831105088) (lf 48932092846103) (lf 48932092846103)) (node (lf 16980091053) (lf 9298167906335885885470) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 738675561106538518) (lf 6376054815) (lf 6376054815)) (node (lf 3375385) (lf 8781695115361749106744) (lf 3375385) (lf 3375385))) (node (node (lf 88255274378863047984037892) (lf 9297861658262689251352) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 9371864818334892130348) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 1071965571220619334) (lf 7449927751) (lf 7449927751)) (node (lf 3359055) (lf 9076870068527682142312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1613957) (lf 783709902542848024) (lf 1613957) (lf 1613957)) (node (lf 16308920467) (lf 117657945423896) (lf 16308920467) (lf 16308920467)) (node (lf 134704470204565) (lf 109963377180726) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 118753162035214) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 99516339658901) (lf 918826688060915747) (lf 99516339658901) (lf 99516339658901)) (node (lf 11511025036863824265240) (lf 9298077833243826683932) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 761883) (lf 139652204838996) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 9445561718239270469668) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 237595) (lf 13423370312) (lf 237595) (lf 237595)) (node (lf 12819226783) (lf 11274813480) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 90168208523300) (lf 141302345474265) (lf 141302345474265)) (node (lf 3211559) (lf 8560262135479863541828) (lf 3211559) (lf 3211559))) (node (node (lf 100617059360903) (lf 756688304577249304) (lf 100617059360903) (lf 100617059360903)) (node (lf 59928551710789) (lf 7527091332868290822190) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 1130533263338471512) (lf 7047028777) (lf 7047028777)) (lf 3227993))) (node (node (node (lf 1384583) (lf 13087473688) (lf 1384583) (lf 1384583)) (node (lf 103916265447573) (lf 86871887822876) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426780905495) (lf 963882476215304256) (lf 65426780905495) (lf 65426780905495)) (node (lf 65428660084791) (lf 828743700665794580) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 47830836387863) (lf 1135001675037114412) (lf 47830836387863) (lf 47830836387863)) (node (lf 516123) (lf 7895981169550786134046) (lf 516123) (lf 516123)) (node (lf 1728667) (lf 138004547862540) (lf 1728667) (lf 1728667)) (node (lf 141304291885280) (lf 1062939679261327396) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 990895282651873428) (lf 1135023662652096579) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 117659019165736) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 1130533259983028262) (lf 1925351) (lf 1925351)) (node (lf 3424565) (lf 8781695123058330501190) (lf 3424565) (lf 3424565))) (node (node (lf 1384613) (lf 9371720692151699734552) (lf 1384613) (lf 1384613)) (node (lf 5436432399) (lf 112161863598126) (lf 5436432399) (lf 5436432399)) (node (lf 8389501005) (lf 1153051255569866860) (lf 8389501005) (lf 8389501005)) (lf 3162467))) (node (node (node (lf 42334217805837) (lf 1008895937198424092) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424767508503) (lf 6715398554930970476572) (lf 65424767508503) (lf 65424767508503)) (node (lf 9076798002144061472918) (lf 16912449600) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024123) (lf 9445804903823055896596) (lf 1024123) (lf 1024123))) (node (node (lf 118208171532435) (lf 13087703092) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 963857187447767070) (lf 2056347) (lf 2056347)) (node (lf 15101305037) (lf 138004279394318) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 9445561719338782097446) (lf 3547567) (lf 3547567))) (node (node (lf 4362313753) (lf 17046683715) (lf 4362313753) (lf 4362313753)) (node (lf 127008023060679) (lf 819749694476828716) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1130522266879852612) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 1099008059235991632) (lf 3547567) (lf 3547567))) (node (node (lf 59926403915789) (lf 98966247473176) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 918833285130879028) (lf 5436448841) (lf 5436448841)) (node (lf 8523735147) (lf 972867685371379724) (lf 8523735147) (lf 8523735147)) (lf 3162487))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 15906218155) (lf 7896026202248525037592) (lf 15906218155) (lf 15906218155)) (node (lf 5704933395) (lf 1135006070465888308) (lf 5704933395) (lf 5704933395)) (node (lf 7449960495) (lf 1044943972181000204) (lf 7449960495) (lf 7449960495))) (node (node (lf 9961448981879698046982) (lf 1144003926019784732) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407855638) (lf 8264925057125391384604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603545) (lf 112163608428616) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056427) (lf 8560027923010472411158) (lf 2056427) (lf 2056427))) (node (node (lf 6715326495144419672198) (lf 12215148598) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575901) (lf 8265042151815214858270) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 738675560972320788) (lf 14832803997) (lf 14832803997)) (node (lf 3162383) (lf 9076861025044543668262) (lf 3162383) (lf 3162383))) (node (node (lf 1297089471254331416) (lf 6346382606463792283672) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1035945575395639430) (lf 1008900880973955116) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241445) (lf 1130534361507938372) (lf 15638241445) (lf 15638241445)) (node (lf 3293509) (lf 1153055653616320592) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 3539327) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 7822338305145354944536) (lf 16040452263) (lf 16040452263)) (node (lf 102762089264516544363790356) (lf 9371954894725486215220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657395038999380072) (lf 1062939679260966926) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 46732801155093) (lf 1008893184392585246) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1008892084880932892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 9298167931624653324364) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023792239) (lf 7305658340891777351716) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 10330573028832560988180) (lf 1335360) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592303) (lf 6715425583125804515368) (lf 4362592303) (lf 4362592303)) (node (lf 17114603743) (lf 1071941933532561430) (lf 17114603743) (lf 17114603743)) (node (lf 3490079) (lf 9445804923614265196600) (lf 3490079) (lf 3490079))) (node (node (lf 8412490009117514285188) (lf 6641539518842936737816) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107668906181) (lf 9371954890327439704108) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 127553751547984) (lf 16040927463) (lf 16040927463)) (node (lf 3375445) (lf 9076897092324469669996) (lf 3375445) (lf 3375445)))) (node (node (node (lf 2617368583) (lf 900803493190197272) (lf 2617368583) (lf 2617368583)) (node (lf 64325255864371) (lf 9371954879332323426328) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 9298167919530025418806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664330421) (lf 1153040260453302286) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117108525670533) (lf 1144006675268616232) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717040857256) (lf 9298167905236374257692) (lf 101717040857256) (lf 101717040857256)) (node (lf 1827037) (lf 138553498501216) (lf 1827037) (lf 1827037)) (node (lf 8658083965) (lf 8781532974780047196196) (lf 8658083965) (lf 8658083965))) (node (node (lf 1269907) (lf 1008918473160097859) (lf 1269907) (lf 1269907)) (node (lf 4362575929) (lf 8265042157312772997160) (lf 4362575929) (lf 4362575929)) (node (lf 140752589668568) (lf 1107975678689460260) (lf 140752589668568) (lf 140752589668568)) (node (lf 3375405) (lf 9076843027138708570180) (lf 3375405) (lf 3375405))) (node (node (lf 1384489) (lf 9371702677753190219800) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 918829986595995694) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1049465172316979368) (lf 1130533264412213352) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3391835))) (node (node (node (lf 13490135173) (lf 756694358065217564) (lf 13490135173) (lf 13490135173)) (node (lf 134702322458773) (lf 8264898035527627112476) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1008922871206674496) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 9445615752638705991700) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 84023517546408279848181766) (lf 1144009971319988270) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548459) (lf 8264925058224903012382) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 90162369617934) (lf 6510321749) (lf 6510321749)) (node (lf 17249042656) (lf 8560262117887677497380) (lf 17249042656) (lf 17249042656))) (node (node (lf 86441664369572064459407374) (lf 1144031961552699459) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 117111747322053) (lf 139649252048936) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 138001057972280) (lf 1925315) (lf 1925315)) (node (lf 3359035) (lf 9076870049835984470086) (lf 3359035) (lf 3359035))) (node (node (lf 15637881001) (lf 7822203197156533583896) (lf 15637881001) (lf 15637881001)) (node (lf 7449747471) (lf 9298122879135705120814) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639725) (lf 1153052355081494638) (lf 139104127639725) (lf 139104127639725)) (lf 3260777)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674276) (lf 9371765728147973521432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309182611) (lf 109963242962996) (lf 16309182611) (lf 16309182611)) (node (lf 131407344877742) (lf 1153052355081388044) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5570207763) (lf 878296495940796446) (lf 5570207763) (lf 5570207763)) (node (lf 135802505339063) (lf 7379508363183486566428) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287332377) (lf 8265105225299742343240) (lf 53332287332377) (lf 53332287332377)) (node (lf 114852675792889672658288700) (lf 7969885235038023893014) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7896026205551489900678) (lf 109955995140131) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4094009373) (lf 9298077834343338311710) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 85222083919892) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 891813886658396216) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 702645109048705048) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 7527172396562072010796) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 138001997496390) (lf 16443547845) (lf 16443547845)) (node (lf 3260743) (lf 9076843038133824847960) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 734173610880778264) (lf 2483134469) (lf 2483134469)) (node (lf 1433769) (lf 9298077831044803428376) (lf 1433769) (lf 1433769)) (node (lf 119311307530389) (lf 900819985864589366) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 91264834125838) (lf 7986913395) (lf 7986913395))) (node (node (lf 83418980840614172431630340) (lf 13087522846) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 7527172387765978988572) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622395033) (lf 9372081008709192351820) (lf 123709622395033) (lf 123709622395033)) (node (lf 115457138711704186097745982) (lf 8781397866791225835556) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 12416393367) (lf 138546787147840) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 98967321215016) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 882795697320525860) (lf 17114587295) (lf 17114587295)) (node (lf 3244321) (lf 8781541999571487998020) (lf 3244321) (lf 3244321))) (node (node (lf 30239724216359) (lf 7822131139562495524888) (lf 30239724216359) (lf 30239724216359)) (node (lf 1044953874296258756) (lf 810743594733699118) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577847527) (lf 130849266335771) (lf 16577847527) (lf 16577847527)) (lf 3359063))) (node (node (node (lf 4765048839) (lf 963877532842246168) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864341) (lf 6198817663272125448220) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426915254343) (lf 918844280247222336) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041812513849524) (lf 6125057704176870785044) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7822230220957885309074) (lf 94562496806956) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101716906541208) (lf 9372080982320913285148) (lf 101716906541208) (lf 101716906541208)) (node (lf 1810587) (lf 16844439564) (lf 1810587) (lf 1810587)) (node (lf 8658083905) (lf 8707755005684329529380) (lf 8658083905) (lf 8658083905))) (node (node (lf 4093878285) (lf 1144026463994478659) (lf 4093878285) (lf 4093878285)) (node (lf 565315) (lf 8265060171711282511912) (lf 565315) (lf 565315)) (node (lf 942183) (lf 891803996086911014) (lf 942183) (lf 942183)) (node (lf 3359023) (lf 1044943972181082182) (lf 3359023) (lf 3359023))) (node (node (lf 57728185999397) (lf 774702703086764056) (lf 57728185999397) (lf 57728185999397)) (node (lf 1062970472097464516) (lf 11677466670) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16040960235) (lf 1130538761970434152) (lf 16040960235) (lf 16040960235)) (lf 3539291))) (node (node (node (lf 13490266265) (lf 89620667170844) (lf 13490266265) (lf 13490266265)) (node (lf 9002839869819446395028) (lf 7379472334386467536924) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 1008923970718318656) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310192311) (lf 1044916484390387732) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 87421443301511) (lf 954862087988478004) (lf 87421443301511) (lf 87421443301511)) (node (lf 1564843) (lf 8264952079822667284510) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 101165472088078) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 9445777891021384646692) (lf 3219847) (lf 3219847))) (node (node (lf 122058542669978) (lf 1135030262339436640) (lf 122058542669978) (lf 122058542669978)) (node (lf 8412670170696942895236) (lf 9297942734051098345516) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 1071957876786708536) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522875) (lf 1044953867785797712) (lf 3522875) (lf 3522875))) (node (node (lf 7181033515) (lf 9297942723055982067736) (lf 7181033515) (lf 7181033515)) (node (lf 12322920488879407022094) (lf 9371954891426951331886) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1135037413930598604) (lf 1153056753127964699) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3375473)))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1597573) (lf 1597573)) (node (lf 61026049777679) (lf 963853888912883736) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 9298077846437966217268) (lf 64327135158341) (lf 64327135158341)) (node (lf 7449976937) (lf 738672804676943886) (lf 7449976937) (lf 7449976937))) (node (node (lf 12013707411) (lf 86865915412510) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 819740898383806492) (lf 100617327796375) (lf 100617327796375)) (node (lf 103971162662587912732344344) (lf 138551887888456) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 141304224653533) (lf 1044917583902015510) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 48929945346069) (lf 112163272884288) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685058205) (lf 9298122870339612098590) (lf 12685058205) (lf 12685058205)) (node (lf 6510338079) (lf 1153006726691160084) (lf 6510338079) (lf 6510338079)) (node (lf 3211543) (lf 1153022668267192376) (lf 3211543) (lf 3211543))) (node (node (lf 1466531) (lf 7895909108658213191704) (lf 1466531) (lf 1466531)) (node (lf 48933703852101) (lf 8265060173910305767468) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1062958374113345606) (lf 7986815079) (lf 7986815079)) (node (lf 3440973) (lf 9445840970003470270552) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630814725) (lf 774708756306296856) (lf 4630814725) (lf 4630814725)) (node (lf 12282405043) (lf 9298113859841822457880) (lf 12282405043) (lf 12282405043)) (node (lf 119311307415701) (lf 12214337590) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880275) (lf 108857020432398) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626131) (lf 92369916002344) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953542169) (lf 7822338307344378200092) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008925627905540248) (lf 123159530176596) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 141304358887615) (lf 8560118002699601379364) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 119309428007061) (lf 918844288233209928) (lf 119309428007061) (lf 119309428007061)) (node (lf 12819292335) (lf 100066832859176) (lf 12819292335) (lf 12819292335)) (node (lf 8657838169) (lf 1130512369127571492) (lf 8657838169) (lf 8657838169)) (node (lf 3227941) (lf 1062957271447371844) (lf 3227941) (lf 3227941))) (node (node (lf 88859811084653856798556166) (lf 9297870665461944008728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 9371756733043346669614) (lf 13758980235) (lf 13758980235)) (node (lf 16577781927) (lf 140754333728848) (lf 16577781927) (lf 16577781927)) (lf 3490135))) (node (node (node (lf 13355901063) (lf 10200834072) (lf 13355901063) (lf 13355901063)) (node (lf 93091568025198314593337364) (lf 7379409283991684235292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 1135017065582231616) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 8560027921910960783380) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1008900885470511148) (lf 1237015) (lf 1237015)) (node (lf 1007677) (lf 92369580261406) (lf 1007677) (lf 1007677)) (node (lf 1826971) (lf 10402529292) (lf 1826971) (lf 1826971)) (node (lf 70926889394241) (lf 9445624768634053771300) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 85837127663780156267462668) (lf 1008922877850550356) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1614019) (lf 8265096200508301541416) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 1044926383417786406) (lf 1990885) (lf 1990885)) (node (lf 3522863) (lf 8560262136579375169606) (lf 3522863) (lf 3522863))) (node (node (lf 128105521160359) (lf 8264916047727113371672) (lf 128105521160359) (lf 128105521160359)) (node (lf 1062970472097464516) (lf 109962840309806) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8389501035) (lf 1130534364192292972) (lf 8389501035) (lf 8389501035)) (lf 3490145))) (node (node (node (lf 111062084173963) (lf 918820090991370268) (lf 111062084173963) (lf 111062084173963)) (node (lf 31339772796967) (lf 94568469331996) (lf 31339772796967) (lf 31339772796967)) (node (lf 8191327264458147414166) (lf 15033172032) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1112522164304265398) (lf 8781623037976501747732) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 118207768879239) (lf 1008905279020490804) (lf 118207768879239) (lf 118207768879239)) (node (lf 1466523) (lf 900806791725056030) (lf 1466523) (lf 1466523)) (node (lf 6241755165) (lf 10402529294) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 9076870031144286797860) (lf 3350935) (lf 3350935))) (node (node (lf 4362330137) (lf 16912449603) (lf 4362330137) (lf 4362330137)) (node (lf 6912811079) (lf 98967589650476) (lf 6912811079) (lf 6912811079)) (node (lf 7047258181) (lf 107762542051396) (lf 7047258181) (lf 7047258181)) (node (lf 3473729) (lf 1099005860212703312) (lf 3473729) (lf 3473729))) (node (node (lf 11745452171) (lf 7527082313574408159256) (lf 11745452171) (lf 11745452171)) (node (lf 6510223433) (lf 8264961099116549947444) (lf 6510223433) (lf 6510223433)) (node (lf 9298226494919463764140) (lf 747687700647411724) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3195253)))) (node (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594819598) (lf 1143997876692058136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 117659824472116) (lf 64327403610133) (lf 64327403610133)) (node (lf 8657936489) (lf 891802890870751246) (lf 8657936489) (lf 8657936489))) (node (node (lf 15944596496403) (lf 954849988058832926) (lf 15944596496403) (lf 15944596496403)) (node (lf 9076653869361651925158) (lf 9371765730346996776988) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691792317210304249880) (lf 116561923440716) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 9445872513900345000124) (lf 8707908120375079010326) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 3825410069) (lf 123151745286179) (lf 3825410069) (lf 3825410069)) (node (lf 16980091037) (lf 138549069316126) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 747682760361295894) (lf 1040479) (lf 1040479)) (node (lf 3375389) (lf 9445777902016500924472) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414891845003001860) (lf 9371648634557661675544) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 8265096202707324796972) (lf 13490512069) (lf 13490512069)) (node (lf 7449927719) (lf 1130534361642156102) (lf 7449927719) (lf 7449927719)) (node (lf 3408207) (lf 9445804950002544263272) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074183301) (lf 819744752580083736) (lf 11074183301) (lf 11074183301)) (node (lf 8929043885775664726162) (lf 9298122867041077215256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9003002018649834406084) (lf 112162400469046) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724904574675183108148) (lf 127550328799246) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108525703317) (lf 918826693899681832) (lf 117108525703317) (lf 117108525703317)) (node (lf 11511056563710617518104) (lf 116558702215196) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 778323) (lf 123159664394326) (lf 778323) (lf 778323)) (node (lf 9445881521099733975230) (lf 7305793448880598712356) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 253979) (lf 1135017070347386952) (lf 253979) (lf 253979)) (node (lf 17114325167) (lf 1134999473396121640) (lf 17114325167) (lf 17114325167)) (node (lf 1153045214564942040) (lf 137999715794980) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3227943) (lf 8781623064364780814404) (lf 3227943) (lf 3227943))) (node (node (lf 6715398561535624495238) (lf 7379454317788934766616) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59928820162629) (lf 8264961095818015064110) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282128667113555558440) (lf 1130537661385048152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3277145))) (node (node (node (lf 1646727) (lf 1144003925751349272) (lf 1646727) (lf 1646727)) (node (lf 134702859493557) (lf 9297870667660967264284) (lf 134702859493557) (lf 134702859493557)) (node (lf 103367511432038939215151174) (lf 1008918473160097856) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 69826975031351) (lf 8560117993903508357140) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 47832447000599) (lf 1135014320024813612) (lf 47832447000599) (lf 47832447000599)) (node (lf 417835) (lf 8264916051025648255006) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 138004682096652) (lf 2056395) (lf 2056395)) (node (lf 17249059068) (lf 1071946878650286116) (lf 17249059068) (lf 17249059068))) (node (node (lf 120958896808090) (lf 1144030862041055299) (lf 120958896808090) (lf 120958896808090)) (node (lf 46734412161093) (lf 9298122875837170237480) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 1153059504457252902) (lf 1990887) (lf 1990887)) (node (lf 3522869) (lf 9003056051943247773766) (lf 3522869) (lf 3522869))) (node (node (lf 12416524453) (lf 6715398552731947221016) (lf 12416524453) (lf 12416524453)) (node (lf 6376005703) (lf 9371864819434403758126) (lf 6376005703) (lf 6376005703)) (node (lf 8389500973) (lf 1153059509154873452) (lf 8389500973) (lf 8389500973)) (lf 3195235))) (node (node (node (lf 9887797112474035109892) (lf 1008913529384468508) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 30239992635415) (lf 783712101364776988) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 17046683712) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1040507) (lf 9445831925420820168724) (lf 1040507) (lf 1040507))) (node (node (lf 118209782145171) (lf 1144013269854871604) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 1008893184392560670) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980386013) (lf 129752774836238) (lf 16980386013) (lf 16980386013)) (node (lf 3178765) (lf 8781541983078813581350) (lf 3178765) (lf 3178765))) (node (node (lf 6509797401) (lf 17047249022) (lf 6509797401) (lf 6509797401)) (node (lf 1035945575462789314) (lf 100067101294636) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 6778560549) (lf 1044942876092203076) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 1108015258624950352) (lf 3178821) (lf 3178821))) (node (node (lf 11068316684945203691532) (lf 9371756720948718764056) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 6510223437) (lf 954862082686713908) (lf 6510223437) (lf 6510223437)) (node (lf 909419) (lf 1044925280483049484) (lf 909419) (lf 909419)) (lf 3211639))))) (node (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 12684992677) (lf 8264961083723387158552) (lf 12684992677) (lf 12684992677)) (node (lf 14430150867) (lf 1144013269854847028) (lf 14430150867) (lf 14430150867)) (node (lf 8523735087) (lf 127550328799244) (lf 8523735087) (lf 8523735087))) (node (node (lf 1204243) (lf 1144000075715338268) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 95667980976156) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348809) (lf 9371864833728054919240) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 8781388851895389683734) (lf 2072701) (lf 2072701))) (node (node (lf 7895918115861830975622) (lf 13087719478) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8389140541) (lf 109961766567966) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 747682760227078164) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 9445804913718660546598) (lf 3211535) (lf 3211535))) (node (node (lf 303139) (lf 6420169582758764707864) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 11543248940) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1153029267149291588) (lf 16443613413) (lf 16443613413)) (node (lf 3162439) (lf 1153056753127964752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 734172511369134104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16040583343) (lf 7896125281440327368728) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632852) (lf 138550545711156) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657395038999380048) (lf 1071946878649925646) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 46732801187861) (lf 1008913529518686238) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 10469507100) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 9371954907919625748556) (lf 123709622493385) (lf 123709622493385)) (node (lf 115457138711704186634747998) (lf 747687703466000420) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 10268893333) (lf 548928) (lf 10268893333) (lf 10268893333)) (node (lf 4362592287) (lf 7379508369780556333096) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1153059503383511062) (lf 15101321375) (lf 15101321375)) (node (lf 3522847) (lf 891820483728162884) (lf 3522847) (lf 3522847))) (node (node (lf 8412526037914533249156) (lf 711652308303462424) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14564270277) (lf 139649520484396) (lf 14564270277) (lf 14564270277)) (node (lf 16577798375) (lf 138004279394384) (lf 16577798375) (lf 16577798375)) (node (lf 3391829) (lf 9445831973799331790956) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4764852231) (lf 918817891968114712) (lf 4764852231) (lf 4764852231)) (node (lf 64324987412517) (lf 138548666662936) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834291348) (lf 9371954895824997842998) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 134705544077493) (lf 1062977062656868366) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717040857240) (lf 9371954881531346681884) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 139653010145376) (lf 1810643) (lf 1810643)) (node (lf 70927023841377) (lf 891802891542118436) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1269899) (lf 13690830915) (lf 1269899) (lf 1269899)) (node (lf 8657575993) (lf 109962437656616) (lf 8657575993) (lf 8657575993)) (node (lf 140752589652184) (lf 1153059504323035172) (lf 140752589652184) (lf 140752589652184)) (node (lf 3391789) (lf 9076861041537218084932) (lf 3391789) (lf 3391789))) (node (node (lf 31338833174565) (lf 6420241640352802766872) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344237589254090412032012) (lf 954858784151830574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108541313192) (lf 1071984265065775208) (lf 128108541313192) (lf 128108541313192)) (lf 3440987))) (node (node (node (lf 1384601) (lf 774708756574732316) (lf 1384601) (lf 1384601)) (node (lf 6936804533563976614036) (lf 92369446043676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 14227767360) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798732086115580952630) (lf 8560181044298291658772) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 87421443301523) (lf 98960543318068) (lf 87421443301523) (lf 87421443301523)) (node (lf 1548443) (lf 95668115193886) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 90170355646478) (lf 6510321741) (lf 6510321741)) (node (lf 3162371) (lf 8781623046772594769956) (lf 3162371) (lf 3162371))) (node (node (lf 104464276209814) (lf 15033720928) (lf 104464276209814) (lf 104464276209814)) (node (lf 8412670172896167502018) (lf 6641611587432091074604) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925283) (lf 972878684984377400) (lf 1925283) (lf 1925283)) (node (lf 3391803) (lf 9445804931310846591046) (lf 3391803) (lf 3391803))) (node (node (lf 1400875) (lf 7895990173451506008088) (lf 1400875) (lf 1400875)) (node (lf 7449665551) (lf 9371909855430677545006) (lf 7449665551) (lf 7449665551)) (node (lf 139104127590573) (lf 1153059509289091182) (lf 139104127590573) (lf 139104127590573)) (lf 3309929)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 900803493190172696) (lf 1433647) (lf 1433647)) (node (lf 8929188018558074372242) (lf 9371846808334429126708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139654017663150) (lf 738671705165299726) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3422740499) (lf 783715955963707422) (lf 3422740499) (lf 3422740499)) (node (lf 101717107859607) (lf 8264952078723155656732) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972287513) (lf 117661166649416) (lf 48933972287513) (lf 48933972287513)) (node (lf 114852675792889672121417788) (lf 8560181045397803286550) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1253401) (lf 109962102112320) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 8265096195010743402526) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 137998642053140) (lf 6510338135) (lf 6510338135)) (node (lf 3277077) (lf 8781541992974418231352) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 7379400274593406222360) (lf 1351843) (lf 1351843)) (node (lf 48933703852103) (lf 109962706092076) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 972886381565771846) (lf 16443547813) (lf 16443547813)) (node (lf 3293511) (lf 9445777919608686968920) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 711652308504789016) (lf 4630618117) (lf 4630618117)) (node (lf 1417385) (lf 9371864807339775852568) (lf 1417385) (lf 1417385)) (node (lf 134705007239381) (lf 918834384642506806) (lf 134705007239381) (lf 134705007239381)) (node (lf 7852679251) (lf 1071947978161569806) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321931657363) (lf 1134996726899245086) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 8265042150715703230492) (lf 35737953558569) (lf 35737953558569)) (node (lf 8265118743802991411352) (lf 117661971955796) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 115457101795695841518534718) (lf 9445480653445977653284) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563877015) (lf 138551552344128) (lf 14563877015) (lf 14563877015)) (node (lf 4228243487) (lf 7379517376979811090472) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 891802890870751259) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 9445624786226239815748) (lf 3277089) (lf 3277089))) (node (node (lf 25841275035655) (lf 7895918115857467949080) (lf 25841275035655) (lf 25841275035655)) (node (lf 1663051) (lf 7896017207143898185774) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 138004682096720) (lf 16040911047) (lf 16040911047)) (lf 3408215))) (node (node (node (lf 1237127) (lf 1008895936929988632) (lf 1237127) (lf 1237127)) (node (lf 64325524299797) (lf 6346391615862070296604) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106488855) (lf 954873077803057216) (lf 48934106488855) (lf 48934106488855)) (node (lf 1103514964915290292) (lf 7305649324896429572116) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7822230218758660702340) (lf 107213926957100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499763) (lf 756691603112132638) (lf 499763) (lf 499763)) (node (lf 1827027) (lf 137998641561612) (lf 1827027) (lf 1827027)) (node (lf 70927023611969) (lf 8781541981979301953572) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6241361933) (lf 1144026468625399884) (lf 6241361933) (lf 6241361933)) (node (lf 581699) (lf 112161460944936) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 91269867634726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408175) (lf 1062958370958999622) (lf 3408175) (lf 3408175))) (node (node (lf 1384615) (lf 7527046284777389129752) (lf 1384615) (lf 1384615)) (node (lf 120960038027460) (lf 1135002771931004974) (lf 120960038027460) (lf 120960038027460)) (node (lf 15906726091) (lf 1153049058358591592) (lf 15906726091) (lf 15906726091)) (lf 3318163))) (node (node (node (lf 900812294652477572) (lf 85766403784732) (lf 900812294652477572) (lf 900812294652477572)) (node (lf 9002857884217955877012) (lf 7527046286976412385308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 14362001472) (lf 122609976533143) (lf 122609976533143)) (node (lf 1144050111280365782) (lf 1062930883168305172) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 100615985504407) (lf 954870335466537012) (lf 100615985504407) (lf 100615985504407)) (node (lf 1564827) (lf 98966650126366) (lf 1564827) (lf 1564827)) (node (lf 8389369941) (lf 107762541953038) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 9003074047650059616292) (lf 3260675) (lf 3260675))) (node (node (lf 2080612377) (lf 1135030259721961539) (lf 2080612377) (lf 2080612377)) (node (lf 8412670172895966150788) (lf 810742495222071340) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876069) (lf 1153059505665212472) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 1062968266563715152) (lf 3350935) (lf 3350935))) (node (node (lf 11745468587) (lf 9371729699350954491928) (lf 11745468587) (lf 11745468587)) (node (lf 5436448841) (lf 138550143057966) (lf 5436448841) (lf 5436448841)) (node (lf 1135037413930598572) (lf 1153059509825962102) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3408241)))) (node (node (node (node (lf 1138823) (lf 3539325) (lf 1138823) (lf 1138823)) (node (lf 11142328850567594852390) (lf 1008889885857677336) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 9371864822732938641460) (lf 46734814781461) (lf 46734814781461)) (node (lf 7449976913) (lf 747687700647411726) (lf 7449976913) (lf 7449976913))) (node (node (lf 14161207443) (lf 107212987432990) (lf 14161207443) (lf 14161207443)) (node (lf 135801968418983) (lf 7896026204447548293148) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691792317210438565912) (lf 139651399532616) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 141304224653501) (lf 1062931982679932950) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410071) (lf 116553870237760) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 9371909846634584522782) (lf 16980091061) (lf 16980091061)) (node (lf 778327) (lf 1153002877058244628) (lf 778327) (lf 778327)) (node (lf 3277079) (lf 8560262128882793775160) (lf 3277079) (lf 3277079))) (node (node (lf 29140078370853) (lf 8264843990133075312664) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874309) (lf 112161729380396) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 1130533262130511942) (lf 7047274567) (lf 7047274567)) (node (lf 3457357) (lf 9003074085033454960744) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1220741) (lf 774702703288090648) (lf 1220741) (lf 1220741)) (node (lf 12148170899) (lf 9371900836136794882072) (lf 12148170899) (lf 12148170899)) (node (lf 134704738771093) (lf 1135007169977516086) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007157) (lf 972886377069330446) (lf 2007157) (lf 2007157))) (node (node (lf 117108525670547) (lf 900812295390167080) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339638497305) (lf 8265060165114212745244) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008925627771322520) (lf 9371954912317672259668) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 140204310388959) (lf 8707691955289546227748) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14564139161) (lf 954873085252239432) (lf 14564139161) (lf 14564139161)) (node (lf 12819292319) (lf 900812289283194920) (lf 12819292319) (lf 12819292319)) (node (lf 106390194929471084095537232) (lf 90165322481691) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3309861) (lf 1071964470836330564) (lf 3309861) (lf 3309861))) (node (node (lf 88859811120682653817520134) (lf 9371657641756916432920) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053954476615417994) (lf 819750793988456494) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15503777959) (lf 1044953871208480856) (lf 15503777959) (lf 15503777959)) (lf 3178841))) (node (node (node (lf 13356032135) (lf 10939990040) (lf 13356032135) (lf 13356032135)) (node (lf 93091568025198314593222676) (lf 7526983236581629083676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65427317907527) (lf 1144024264971190336) (lf 65427317907527) (lf 65427317907527)) (node (lf 69826975260759) (lf 8707601874500905631764) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 47830433718291) (lf 1008900880973979692) (lf 47830433718291) (lf 47830433718291)) (node (lf 516147) (lf 774706001621647390) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 16844980236) (lf 1728715) (lf 1728715)) (node (lf 8657838145) (lf 972867685371740196) (lf 8657838145) (lf 8657838145))) (node (node (lf 103364630364308) (lf 14227767363) (lf 103364630364308) (lf 103364630364308)) (node (lf 1630403) (lf 116559507521576) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 1130531060959739942) (lf 1876163) (lf 1876163)) (node (lf 3375413) (lf 9445705852119044259910) (lf 3375413) (lf 3375413))) (node (node (lf 15637749927) (lf 94568200896536) (lf 15637749927) (lf 15637749927)) (node (lf 129757137707204) (lf 9371846805035894243374) (lf 129757137707204) (lf 129757137707204)) (node (lf 7315742797) (lf 1130537662727225452) (lf 7315742797) (lf 7315742797)) (lf 3514795))) (node (node (node (lf 42333143932939) (lf 954870333855924252) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339772698647) (lf 9297933718055750565916) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1135030259721961536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1144050110474928310) (lf 8781695095570539806740) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 118209782161559) (lf 12080930868) (lf 118209782161559) (lf 118209782161559)) (node (lf 2056371) (lf 918821190502973470) (lf 2056371) (lf 2056371)) (node (lf 8389369885) (lf 16844980238) (lf 8389369885) (lf 8389369885)) (node (lf 3449251) (lf 9445804912619148918820) (lf 3449251) (lf 3449251))) (node (node (lf 6509813785) (lf 16913031292) (lf 6509813785) (lf 6509813785)) (node (lf 4899528711) (lf 9297969755648862617644) (lf 4899528711) (lf 4899528711)) (node (lf 7047258149) (lf 138001863278660) (lf 7047258149) (lf 7047258149)) (node (lf 3506497) (lf 1108013059601662032) (lf 3506497) (lf 3506497))) (node (node (lf 1417261) (lf 7896017195049270280216) (lf 1417261) (lf 1417261)) (node (lf 663625) (lf 100067638165556) (lf 663625) (lf 663625)) (node (lf 1135037413527748780) (lf 891802890870751244) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3441023) (lf 1204363) (lf 1204363)) (node (lf 11745452199) (lf 7822320290746845429784) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 9371909858729212428340) (lf 51132995510293) (lf 51132995510293)) (node (lf 7315726417) (lf 90165322481678) (lf 7315726417) (lf 7315726417))) (node (node (lf 46730922074131) (lf 954870333990141982) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361651925142) (lf 918820090991345692) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622509781) (lf 9298113888429124780108) (lf 123709622509781) (lf 123709622509781)) (node (lf 9445872513899808129212) (lf 8781695096670051434518) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 5972893717) (lf 123156241842240) (lf 5972893717) (lf 5972893717)) (node (lf 1135011022027194524) (lf 139648580960286) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 778271) (lf 891797948437413910) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 9076861034940148318264) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 6198817661073102192664) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906183) (lf 117659287601196) (lf 128107668906183) (lf 128107668906183)) (node (lf 7986798663) (lf 1153030366660919366) (lf 7986798663) (lf 7986798663)) (node (lf 3457359) (lf 9445831971600308535400) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221666949) (lf 89620398735384) (lf 13221666949) (lf 13221666949)) (node (lf 1482805) (lf 9371909843336049639448) (lf 1482805) (lf 1482805)) (node (lf 8117540287063797563540) (lf 116560447045686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664576181) (lf 130849266335758) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 99516071190661) (lf 918841537642201128) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107974297) (lf 8265105201110486532124) (lf 101717107974297) (lf 101717107974297)) (node (lf 778267) (lf 9371954913417183887446) (lf 778267) (lf 778267)) (node (lf 9445881521099197104318) (lf 882795692287361060) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 221195) (lf 954875276826345539) (lf 221195) (lf 221195)) (node (lf 17114325151) (lf 7527172394363048755240) (lf 17114325151) (lf 17114325151)) (node (lf 123709958095064) (lf 972867689868099620) (lf 123709958095064) (lf 123709958095064)) (node (lf 3260711) (lf 8707908145663846449220) (lf 3260711) (lf 3260711))) (node (node (lf 8486285992611741450374) (lf 7895963151853741735960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 100067235512366) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542600) (lf 1153040262265569368) (lf 128108541542600) (lf 128108541542600)) (lf 3293529))) (node (node (node (lf 1253509) (lf 1143997876692082712) (lf 1253509) (lf 1253509)) (node (lf 101716973625493) (lf 756690503600504860) (lf 101716973625493) (lf 101716973625493)) (node (lf 103366625961301253300994070) (lf 13690830912) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13798732086116386390102) (lf 8781478922788425629716) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 84022336846697872777953286) (lf 95668450885678) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 94905178124558540946620442) (lf 94568603549726) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 138005084798988) (lf 1663131) (lf 1663131)) (node (lf 141304291885280) (lf 1098968476817162276) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 1302559) (lf 14362632278) (lf 1302559) (lf 1302559)) (node (lf 97926090784102505085681668) (lf 123156577386536) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 882806692436803640) (lf 1892547) (lf 1892547)) (node (lf 3424567) (lf 9076843028238220197958) (lf 3424567) (lf 3424567))) (node (node (lf 15637749925) (lf 783709902341521432) (lf 15637749925) (lf 15637749925)) (node (lf 7449747527) (lf 8265096203806836424750) (lf 7449747527) (lf 7449747527)) (node (lf 7315497005) (lf 1130537662861443182) (lf 7315497005) (lf 7315497005)) (lf 3309923))) (node (node (node (lf 9887797121270128132100) (lf 10940022812) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 65424633258023) (lf 7379481341585722294300) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 1144052852273938496) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 7231862349700968775702) (lf 2072827) (lf 2072827))) (node (node (lf 100615985488007) (lf 100066497396790) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 10603724830) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 130852286480398) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 1044926379995037734) (lf 3195149) (lf 3195149))) (node (node (lf 6510092317) (lf 1144052852273938499) (lf 6510092317) (lf 6510092317)) (node (lf 963880284776317062) (lf 918828887084367916) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (node (lf 3195205) (lf 1153051255569743952) (lf 3195205) (lf 3195205))) (node (node (lf 11068532865973856059428) (lf 819738699360550936) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223433) (lf 963869282075672628) (lf 6510223433) (lf 6510223433)) (node (lf 1040495) (lf 1071946878649925644) (lf 1040495) (lf 1040495)) (lf 3252619))))) (node (node (node (node (node (lf 548871) (lf 3219847) (lf 548871) (lf 548871)) (node (lf 15906218149) (lf 100065759117336) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 7527172400960118521908) (lf 14295916691) (lf 14295916691)) (node (lf 139654017663206) (lf 1153040260453302284) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1543675923) (lf 756694358199435294) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669491) (lf 9371729701549977747484) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332287348761) (lf 8265096218100487585864) (lf 53332287348761) (lf 53332287348761)) (node (lf 114852675792889672658419804) (lf 8781532967083465801750) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7896026205551489900690) (lf 1135007169977540662) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 8265060166213724373022) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 882790749048438804) (lf 14832738461) (lf 14832738461)) (node (lf 3244303) (lf 882806687403638840) (lf 3244303) (lf 3244303))) (node (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 1135001672419377196) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1153059506470518852) (lf 15906676933) (lf 15906676933)) (node (lf 3211591) (lf 8781695132953935151192) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 702645109250031640) (lf 1089541) (lf 1089541)) (node (lf 1071961176664260774) (lf 8265060162915189489688) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102762974726246480931749908) (lf 139650057355316) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1657395038999347280) (lf 1098968476816801806) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 83417800140907063963435012) (lf 10940039198) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737953558581) (lf 1134992876326354972) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622493337) (lf 138552156323916) (lf 123709622493337) (lf 123709622493337)) (node (lf 115457138711704186634747966) (lf 7969741127546529169444) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 101715094462613) (lf 1597504) (lf 101715094462613) (lf 101715094462613)) (node (lf 8523358271) (lf 7822230227550390878248) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 747687708499165220) (lf 17114587351) (lf 17114587351)) (node (lf 3178785) (lf 7969885260326791331908) (lf 3178785) (lf 3178785))) (node (node (lf 8412526040113556504708) (lf 7379409281792660979736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638012101) (lf 9372080991117006307372) (lf 15638012101) (lf 15638012101)) (node (lf 15638257863) (lf 129752774836304) (lf 15638257863) (lf 15638257863)) (node (lf 3424597) (lf 9445831974898843418734) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617434119) (lf 954846689523949592) (lf 2617434119) (lf 2617434119)) (node (lf 31339638464533) (lf 139648178307096) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 138550679928886) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 1071986461069115406) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 6641530511650192507012) (lf 810742495423397932) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 833265998702641304) (lf 138548935098396) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1810635) (lf 9372081019704308629600) (lf 1810635) (lf 1810635)) (node (lf 70927023841345) (lf 7969885242734605287460) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1286173) (lf 13691805772) (lf 1286173) (lf 1286173)) (node (lf 11806492703664705601592) (lf 9298059825442386935848) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 828753601303609382) (lf 942181) (lf 942181)) (node (lf 3440941) (lf 9445831951809099235396) (lf 3440941) (lf 3440941))) (node (node (lf 57727112241189) (lf 6641602569237720039448) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827939109294114947084) (lf 963865983540789294) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108407095464) (lf 1130534363923857512) (lf 128108407095464) (lf 128108407095464)) (lf 3473755))) (node (node (node (lf 1646745) (lf 783715955829489692) (lf 1646745) (lf 1646745)) (node (lf 9002857885867424759972) (lf 6715389547731715719196) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415255) (lf 1135023662652096576) (lf 135804250415255) (lf 135804250415255)) (node (lf 140204310421719) (lf 8781541973183208931348) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615582834835) (lf 107214463828020) (lf 100615582834835) (lf 100615582834835)) (node (lf 2056381) (lf 9371729702649489375262) (lf 2056381) (lf 2056381)) (node (lf 8389402717) (lf 90168208162830) (lf 8389402717) (lf 8389402717)) (node (lf 3187075) (lf 8781695104366632828964) (lf 3187075) (lf 3187075))) (node (node (lf 122056462254230) (lf 15033172035) (lf 122056462254230) (lf 122056462254230)) (node (lf 7822338331541218279556) (lf 6715398563727063498796) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990851) (lf 1044936279022436408) (lf 1990851) (lf 1990851)) (node (lf 3473723) (lf 9445831952908610863174) (lf 3473723) (lf 3473723))) (node (node (lf 3154485291) (lf 8264925054926368129048) (lf 3154485291) (lf 3154485291)) (node (lf 12322920488879407054918) (lf 123156980039726) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 130307497500845) (lf 1130538762775740532) (lf 130307497500845) (lf 130307497500845)) (lf 3342697)))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 918817891968090136) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 8265060178308352278580) (lf 1744981) (lf 1744981)) (node (lf 139654017630382) (lf 81369229328398) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 5570224147) (lf 810734798842003486) (lf 5570224147) (lf 5570224147)) (node (lf 135802102669479) (lf 98966515908636) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287234073) (lf 123158724870216) (lf 53332287234073) (lf 53332287234073)) (node (lf 114852565098911132447113276) (lf 8781541974282720559126) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1677910037) (lf 112161125400640) (lf 1677910037) (lf 1677910037)) (node (lf 8389107741) (lf 116558836432926) (lf 8389107741) (lf 8389107741)) (node (lf 794719) (lf 1044920335634071572) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 1044936275599687736) (lf 3326229) (lf 3326229))) (node (node (lf 1368227) (lf 7526974227183351070744) (lf 1368227) (lf 1368227)) (node (lf 57729796874311) (lf 9298059827641410191404) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 1044943975603830854) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 9076861052532334362712) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2483200005) (lf 878288798956634136) (lf 2483200005) (lf 2483200005)) (node (lf 11678351528) (lf 7896161310237346398232) (lf 11678351528) (lf 11678351528)) (node (lf 121510599237781) (lf 963870381587300406) (lf 121510599237781) (lf 121510599237781)) (node (lf 16577896691) (lf 101160438923278) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 1134993975838007326) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737953558553) (lf 109961632350236) (lf 35737953558553) (lf 35737953558553)) (node (lf 1008925627905638552) (lf 9298122900026426048596) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 141304358953199) (lf 7305739405685070168100) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12416393365) (lf 139648916504640) (lf 12416393365) (lf 12416393365)) (node (lf 8523341871) (lf 7527091329569755938856) (lf 8523341871) (lf 8523341871)) (node (lf 6510338137) (lf 891802896575283236) (lf 6510338137) (lf 6510338137)) (node (lf 3178789) (lf 972885277557784644) (lf 3178789) (lf 3178789))) (node (node (lf 56628003282983) (lf 8264852997332330070040) (lf 56628003282983) (lf 56628003282983)) (node (lf 630859) (lf 8264952088618760306734) (lf 630859) (lf 630859)) (node (lf 16040911015) (lf 138005084799056) (lf 16040911015) (lf 16040911015)) (lf 3424599))) (node (node (node (lf 1368199) (lf 1008889885857701912) (lf 1368199) (lf 1368199)) (node (lf 64324987297813) (lf 6420178592157042720796) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254295) (lf 1008916274136809536) (lf 65426915254295) (lf 65426915254295)) (node (lf 9298262528114529304756) (lf 738671708118220820) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7822230220957683957892) (lf 918841537910636588) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 499755) (lf 7379454321087469649950) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 90170355646476) (lf 1827019) (lf 1827019)) (node (lf 8658067553) (lf 9002902910864219226148) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537050976269) (lf 1008922875703066708) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 9298077839840896450600) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 137999850012710) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1071965570347958342) (lf 3457327) (lf 3457327))) (node (node (lf 15637749927) (lf 7822194189957278826520) (lf 15637749927) (lf 15637749927)) (node (lf 129756131049668) (lf 1144009971319963694) (lf 129756131049668) (lf 129756131049668)) (node (lf 16040943819) (lf 1153059508886437992) (lf 16040943819) (lf 16040943819)) (lf 3375457))) (node (node (node (lf 1006739467) (lf 107212853215260) (lf 1006739467) (lf 1006739467)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1135024762163740736) (lf 135804116066455) (lf 135804116066455)) (node (lf 1144050111280365750) (lf 1071938082557263892) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118208171548823) (lf 963869282075697204) (lf 118208171548823) (lf 118208171548823)) (node (lf 2056383) (lf 8264961087021922041886) (lf 2056383) (lf 2056383)) (node (lf 6241820701) (lf 138001863180302) (lf 6241820701) (lf 6241820701)) (node (lf 3285391) (lf 9076861023945032040484) (lf 3285391) (lf 3285391))) (node (node (lf 4362330141) (lf 1144037461594194016) (lf 4362330141) (lf 4362330141)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 891820488761327684) (lf 7315726437) (lf 7315726437)) (node (lf 3375425) (lf 1062977062656868432) (lf 3375425) (lf 3375425))) (node (node (lf 11611234443) (lf 810731500105793560) (lf 11611234443) (lf 11611234443)) (node (lf 6510223437) (lf 139649654702126) (lf 6510223437) (lf 6510223437)) (node (lf 1067481769849749676) (lf 90162369511436) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3457393)))) (node (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 11142328842320922066958) (lf 10201071640) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327403610181) (lf 8265096207105371308084) (lf 64327403610181) (lf 64327403610181)) (node (lf 8657952873) (lf 828752495148040206) (lf 8657952873) (lf 8657952873))) (node (node (lf 7748434236364146507923) (lf 918821190502998046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 8264961085922410414108) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691760790363645214744) (lf 9372081006510169096264) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139104664527037) (lf 1071939182068891670) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5972893719) (lf 116561319460928) (lf 5972893719) (lf 5972893719)) (node (lf 12684992669) (lf 123155906297886) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 1153059503249293332) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 8781623057767711047736) (lf 3326231) (lf 3326231))) (node (node (lf 29140078338053) (lf 85772107743256) (lf 29140078338053) (lf 29140078338053)) (node (lf 57730333745221) (lf 9298077842039919706156) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047274535) (lf 1071965573368102982) (lf 7047274535) (lf 7047274535)) (node (lf 3490125) (lf 9076861061328427384936) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1351813) (lf 783715955561054232) (lf 1351813) (lf 1351813)) (node (lf 12282388627) (lf 8265105198911463276568) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 7896107283534492270646) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 1044943972181000206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 86321931657349) (lf 900827139132686376) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953443865) (lf 112160655638556) (lf 35737953443865) (lf 35737953443865)) (node (lf 778333) (lf 138552693194836) (lf 778333) (lf 778333)) (node (lf 140204310388927) (lf 8781478931584518651940) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 972878684850667668) (lf 13422362691) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 17114325175) (lf 1008898681950699560) (lf 17114325175) (lf 17114325175)) (node (lf 141302345490649) (lf 90170356006948) (lf 141302345490649) (lf 141302345490649)) (node (lf 3162407) (lf 1153029265336959044) (lf 3162407) (lf 3162407))) (node (node (lf 88859811120685952352403462) (lf 6715371531134182948888) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 7379517380278345973806) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 1130531064315183192) (lf 1908841) (lf 1908841)) (lf 3211609))) (node (node (node (lf 1253511) (lf 10201096216) (lf 1253511) (lf 1253511)) (node (lf 101716973740181) (lf 8264852999531353325596) (lf 101716973740181) (lf 101716973740181)) (node (lf 52232641372183) (lf 954875276826345536) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975260727) (lf 8781388850795878055956) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 30238650343447) (lf 11544059948) (lf 30238650343447) (lf 30238650343447)) (node (lf 516139) (lf 7527046288075924013086) (lf 516139) (lf 516139)) (node (lf 2056403) (lf 127553751547916) (lf 2056403) (lf 2056403)) (node (lf 141304359002337) (lf 1044925280483409956) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 120956816408724) (lf 14228676692) (lf 120956816408724) (lf 120956816408724)) (node (lf 1663171) (lf 9298113868637915480104) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 1062940781927301158) (lf 1876131) (lf 1876131)) (node (lf 3391797) (lf 8707908146763358076998) (lf 3391797) (lf 3391797))) (node (node (lf 12416524453) (lf 9297933715856727310360) (lf 12416524453) (lf 12416524453)) (node (lf 5436432455) (lf 8265060175009817395246) (lf 5436432455) (lf 5436432455)) (node (lf 7315693645) (lf 1153051255569743899) (lf 7315693645) (lf 7315693645)) (lf 3539297))) (node (node (node (lf 42333143932933) (lf 963877533110681628) (lf 42333143932933) (lf 42333143932933)) (node (lf 65424767508519) (lf 9371720694350722990108) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076770979996205891734) (lf 1144037459110920256) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9372058511608756486326) (lf 9076861015148939018260) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 100615985488019) (lf 12080144436) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 954849988058808350) (lf 2056363) (lf 2056363)) (node (lf 15101305045) (lf 127553751547918) (lf 15101305045) (lf 15101305045)) (node (lf 3482023) (lf 828753596270444582) (lf 3482023) (lf 3482023))) (node (node (lf 6510092319) (lf 17046986878) (lf 6510092319) (lf 6510092319)) (node (lf 98531217821732469624815622) (lf 9371756731943835041836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 972885282054144068) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 1153049056546455632) (lf 3522881) (lf 3522881))) (node (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 794705) (lf 9371765743541136310324) (lf 794705) (lf 794705)) (node (lf 1957999) (lf 90165322481676) (lf 1957999) (lf 1957999)) (lf 3309941)))) (node (node (node (node (lf 1335435) (lf 3473791) (lf 1335435) (lf 1335435)) (node (lf 16040452267) (lf 8265042148516679974936) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 123157382692916) (lf 64327135043605) (lf 64327135043605)) (node (lf 8657936465) (lf 972867685371379726) (lf 8657936465) (lf 8657936465))) (node (node (lf 29139004497941) (lf 963857187447791646) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076626847213796245654) (lf 954848888547180572) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441764553) (lf 8265105227498765598796) (lf 119311441764553) (lf 119311441764553)) (node (lf 9335178535360133824700) (lf 9076843001849941131286) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 48932092846101) (lf 123151745310784) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564735) (lf 8264916056523206393896) (lf 1564735) (lf 1564735)) (node (lf 8523603999) (lf 137998776270870) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 9445795916415010439224) (lf 3522845) (lf 3522845))) (node (node (lf 6641602578041397330052) (lf 6346391613663047041048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564270279) (lf 123156845821996) (lf 14564270279) (lf 14564270279)) (node (lf 7986798631) (lf 1153059506604736582) (lf 7986798631) (lf 7986798631)) (node (lf 3490127) (lf 9076870070726705397868) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13221798021) (lf 83567380529176) (lf 13221798021) (lf 13221798021)) (node (lf 31339638579237) (lf 123155503644696) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 117659958689846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664461525) (lf 134148203872270) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108257235077) (lf 1008898686447255592) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973658265) (lf 117658213859356) (lf 101716973658265) (lf 101716973658265)) (node (lf 680011) (lf 138552827412566) (lf 680011) (lf 680011)) (node (lf 9408965512754617893054) (lf 7969876235535350530084) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1286299) (lf 954875284275494988) (lf 1286299) (lf 1286299)) (node (lf 1144019320927797406) (lf 7822320299542938452008) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1153045214564942040) (lf 1044925283906158628) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309863) (lf 8781695121958818873412) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 8264898033328603856920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 9371765740242601426990) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108541542568) (lf 1153059507812696152) (lf 128108541542568) (lf 128108541542568)) (lf 3342681))) (node (node (node (lf 1384581) (lf 734173611149213724) (lf 1384581) (lf 1384581)) (node (lf 134702591025317) (lf 7379454319987958022172) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1135019264605519936) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 13798732086116386390070) (lf 8560172037099036901396) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 84023517438318590189256710) (lf 1008901984982138926) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1564861) (lf 9297933719155262193694) (lf 1564861) (lf 1564861)) (node (lf 9224371956932425629850) (lf 140754333728780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304291885280) (lf 1107975676206120996) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 2080563215) (lf 14362001475) (lf 2080563215) (lf 2080563215)) (node (lf 97926681079912863791333380) (lf 9298167911833444024360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 891813891691561016) (lf 1892515) (lf 1892515)) (node (lf 3178809) (lf 9445777909713082318918) (lf 3178809) (lf 3178809))) (node (node (lf 1515689) (lf 7379481339386699038744) (lf 1515689) (lf 1515689)) (node (lf 5436399631) (lf 116559910174766) (lf 5436399631) (lf 5436399631)) (node (lf 68726792233005) (lf 1153052355081388059) (lf 68726792233005) (lf 68726792233005)) (lf 3178857))) (node (node (node (lf 9887797121271134789636) (lf 10469531676) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 34638307581975) (lf 7822203199355556839452) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 7896125307828606435400) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 7305649325995941199894) (lf 2089211) (lf 2089211))) (node (node (lf 118208171532423) (lf 954863182198366262) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 1134993975837982750) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 138004682096654) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 1071947978161913894) (lf 3244301) (lf 3244301))) (node (node (lf 6510092313) (lf 5829873772398985314328) (lf 6510092313) (lf 6510092313)) (node (lf 1035937878814244998) (lf 954857684640202796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16443580645) (lf 1130533261996294212) (lf 16443580645) (lf 16443580645)) (node (lf 3227973) (lf 1108016358136594512) (lf 3227973) (lf 3227973))) (node (node (lf 11068532865973856059404) (lf 7379517368183718068248) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5839167571) (lf 1008905279020466228) (lf 5839167571) (lf 5839167571)) (node (lf 8523735087) (lf 1044936275599491084) (lf 8523735087) (lf 8523735087)) (lf 3309943))))))
set_option maxRecDepth 524288 in
private def p25554 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42fe85f85ea8ccb18bc34886468cc311bc740454b8cca152c33050eb82be3872874c6ef21cf3b6c872c3e51c39436e01e90daa1c7073c2df50e1830e16840da50df8b52074a86ec40f08660d8475e50db87460daa86cc34d0b3a112c1bb46ef84461bba86bc223037943562188edd009e3a940268e81001a005c13a8115207e429c7278737026210cc40280cd0ebe08f415c50d3867a14ac0b4503f84ea092c81f90a6a1a33ff43c350cf886a433613080cc9fbf3f7c0db50cb8f9a1cfa864c10d026a04bc76a8e4f089a021c06f50c78ade16ea33bc5ab0cee43162b08610a1870a4476f50c1830e165c2a650bf8ac2191a82ec34b0af2105c1b0447986aa0e6c82e447788ee133423c50bd80aa3f1285dc62f0b1615aa85cc41906c142ce85890b301c142de08a8eb08863162c218905e9f930d4c7e450b58502429a06fc34d06ee037c859c26f0f1542c62ce845906ed42be096804d00d90a862d8805107010a7e14f82e9054142b6020815f01bd42ae2bf85c2a1530104037800aa087061482150a7830e428a39dc0830e761ff438350a588ca0e02851c597008e06d21bdc35506f542860c38087022209d40da80e10e7a09be3f4871484d709bc170826aa13f13dc290853c9ff701547fd509d8216300c1868b6c82170c1417f830116e9041e0858017020d426e158909993f20adc60040c78122031a84bc6371575425627b8651894a14f2325c6510aa6192a2fac01d1f9d17c62fa85510be1424e27c83d4a12320443a4c7f10e91423e0ab80911f9d423629e852321171b6c2a150898b2a16ea843c1e70431069e2c781a6a10b0864405c80b101a1d32841c2e505be14940b541c1866a0ce40e050818cf617f47df507f86660a627e1c091020919d610c867b1f8519c604880cc8a8b19c42ad8674812b050404a84de8a87151426185428ed7208c3aec2dd0ef21daa141c283103a200c3ae507d827e056a83dc5250a7941e63c388070fe5095e12b80c6a0ef06440f78024a0eb09dc0da5073841a182a838c0190ad5089611286b30c1141be1a6804b06ed1fd63f487f4a0db08cc17d506b84da0b2a834c18f0b5e15aa833c60f0fbd41962109063901e1e9e40187a6a0c319e47df505f86a60e9482ec03906d518ce2b586810c66137a82dc5a30b7d41661918346a0af0c14344505589ce1a1a829c34b06bd41464028784a09f09dc596504d823605241fa898c833306140cc46898cf21a22343c6790d0d412e33c83090d1141261a58573072a0d7a823c60b03da0bea822c20305f5410e1238575005e066a820c573072e16ea81fc2b90e6e20143af503d8c861a6a81dc091019140e6295833d0d793f2e19a8fcaa06f13fc1b183cc8cd719fc293866b0d7540d618685df0d1905a60a08168a06713c42ec8fbea06340c463b86c318e940c636586d1198d1a76282869ca05f0fdc36485fd1f01034633e869b0d3a18bc2c2856a8197032c00780d084bf002400183bd00f5076e0c680370b1a097c0ed81a4a05b00f41b346eb8dd61ba23fcc0530ff140667dc87ce8ff30d5423785b107051d8619d86be83a7063c14681d3037d1bbe0c785a9039e06f2373c75f0ec21b9c37787f90fc6001e33185470b7500060038001203140ae01e80cca05320143ef50278122042235fc67f0d7d33fe1a9818d007e00923adc40f092d0f262c383c906d9001600280010eb533f667f8cfd09bd409639887e0a047163c01f8368a0431f343c1475b81561d6c24b4731900e1cc280fc62f0ce51c3e2d390128de71efc05486f30e1d4076012901b828a01ca10ec221043a0bea80cc5730b763fbc1b050178fd21eea80ac35506f9404e1aa837e9f8b0d5480947218dee1c823cecfc50f39404e2da837ea02316cc0df500f8122040a7d8c4fd1f61403618b8158817f030c05a8024816302c405f802482b3140c0ac500b89fe10f2804c3550705401e1aa85b5070540163bf86ff8ffa1bfa3ccc8190f31400e3c090018fd21c327f9c4f907991d6e7f9870a8df31be43ad4fff8cfa1a727fec8070ef93fee2da81be8f5720643d546f78dee1e723a2c80d0e893fe67dd87d09fef1eac40c88088f671f543d946f58dea1eba7f6c13f1fd91cd63c187cd0e693fd63be8ff3900e1eda7f8c5071f653ede2a68fb70ef53fb62848fec9fdf1df440387e09fdb0c6c0ad46258fd618922e3c7591006203a2e2c5c50a9e171a7f5c55b0ac2181a7f4c54f0aa2181a3f5c81710321faa7f3cfd50bb6204431287ef8dee1fba7eac30b1fa93f967dc88089fc719ec28d85fd0d493f860c8819305f53f7e39b88050ef53f7633e83190bd21a7a7e6c6791f993f6e7e98346971f0c141808b8e812b02540b44757901a1d5a7ecc35706b2137a7ebc3ff08bd3ef67de86289fab13d42ed868c9fa73eec3b84fd1862602e47d64fcf82b6055c18980cc9f9b13d43454fcb828203b40b44fc98b160daa397c72f0c1f201439b460d8c1a15643074fc790460d1c3bbc6f90eed1d4e37c87528fb31b9c3ec854c9f873f0c3554fc58fe2207a7e1c81f0e9f1fc43a7474b90321d2a7e0c14102d53efe312868d1f7b1fb47ddc80d10151c8e3ea87229f73206440b4fb7900a1f627dac81710321dba7d9c13f1f630c5c0ad4159827e02ec0ac4faf8ac215640a0816901de03b43394fad827e05627d5c6010c4d) (q (ReplayFast.packedGroup 6 0x3ec1c88e4f0b2a0d340c7804f0cc63b7c2d9903f1d0211341bb878b0fd21c548928271039a06fa81fce4f0cc63b7c02781cd20211c5e01890411fde42e2331c0fb0722112c86c87870f0a201c40286fd0f6a125c207841b08323b7475e858b06a600e420ac36d076e37dc70e8029029201bc03d41d39d62393c07d8ec50b2a074c1c58ebd08623b7420a812d1d02021c3318edf0e2e3a943d7c1c9207d1c5e762818f009e16cc0e691548cc718ac13c845901c2198c8228716882b393c75880fb1d8a0e2c75e84311dba092c13589f883a711f47588e4f01f63b142ca8d391a6a453c740812d03a63af42b991571d4a07248ac908900620d343f087df100e20143be878506be0d841bb841d082a14541d784c10f5e117a8acc1c90b3e419e83385baa2af453c740804d22a73b148a1c1cd22863872808c18f052e40428a1c18f22860f940de85af1db5074e21883a503a5453e7588e4f1d8a021c8598edf229e3a94027915322ad453e07d81c9229d455e76285b322ad42ce1a690b2a2af063c8aad1430379454e7278eb11d8a070c8a781cd1d4945460c781c102c9453e07d9109207e1d0476e876d08621f9c75e8573211117d628385f4a1df063c87747a5901a1e928a6c6131db142e61a585732171452e2e591499dc2185c76d5141867a0bea862c34d228142ee862866c8bc300f407d85bb218e15b42b88ed91dba18bc21c90bb06da1784323514786960d828a2c187036944260c385972211450e11190e6800f165c0c381b50e821db43f38801000d44f60c7913ca28311341bb513f886604cc25847af8f5e200c3e2513d851a3fea89dc571211143be2d990eea2733fbc8445125810e044c070446b825e4492234c46b08d144de1c29012a14b014c852442b8856137a237c35500a611bc1c05135808e4282899c1e10b8144c62d3912f86aa01441bf4ed78af2107c31d4703900a1c0a07dc0fb070a448c76b512d8262449601a806ca1b7160486d50e9809643a286dc43321b51d8e40c876305b903ee07d91251dad44ae13882c8a24f0a0487949df934e449c4ef50f7a1ee417c75e51298a5605aa893c33902c9449602d912383c21712890d0f721b9447e2b0860aa167116413c90b2a2071e1440287b5092d03ee76b80fb21bf0d542d383a106fd430e0c78ffa888b049403644418882131422247bd883200c424b87b70f7a201c3e6877d0ffe0d842a38662a0e7012c881470b898611c20e9ce4f1d623b74135824b13e103ee7628ed701f6078c0e9870b1d02437c752907307520e9c76a90c31d79432608e8e4ea1871684025810d069a0474727809109260ddc3c388070efa37dc016905d223e3b72839c1e30b891c2e38583a9022e3b52385c10d03c601b401a86b7821e393a249c4470896430c084428f889a0d3402483770f0a20143da8787100e1c2c09790c91c9e021c0188419015205c424941d39dae3b1407d81d3074e3af41d48ed503c6019c6fb802d051e437c75290e51db6168c2df85510afe3b7482e90730d6d0a3e76b8ec501f6074c1d38ebd1bee00b403383a91daa078c1a68e810092113414785a106ee1e1c403877d0e16417476e911b1c9e447e13082caa23700b40438419029202a2147cec51daa3a042268ed703c63a940c785a9037e0a3c23b8a388d6f16840c38e1d008a0d3469b87830ef61f34402873f0f0a06dc1bb90d904e20f942238edf1db6151408386b58d6e1ad40b540df808a0d34226815f06ee037c3c480090ffa1c1c04141d383c6074c740812b223d074e0f181d31d4a16840258df72236447e0368039006a3af47278df71a6e44740a48ed5131a10640ab8503143944767278df71a6e05244c681570a0613f425a511b869a04d4097805d1daa393c2268087005205241bb8787100e1c2c054840f0836106476e8ebd0afe445e1a9836a83a70d340c785a903a606fc8558e8104e20a3c76e80491dbe18ac2ce845921e642c207dceb101f6078488b810d00da00d488cc11b1c9d445e1d490fb82423b52874d0e10b3e09c487d8ede81f73ac48748e8103c203ea7efc50302ad03ee76285c5222e3a941d38ebd07523b546fb8d3700ce387442a91131fbe168c2d28edb1dbe084c13b844b13d203ec5034fdf9d8a16840258187005a446410685bf142e15fc76e905d055a3f7a88cce1d13d2084c76d85bf0aa2182a88bc3a91daa3b1469b818f0b5206fc0de82971dbe112c07dc06700c228e442c80fb004a07cc03984d5099e11c2874cdf71d623b141a680d3009207848748ea50b4209d42e283a9074e3b5475e844d005a0ddc3c388070efa417476e857f0b7e169414f8477187d43a68748ec4a22b05940af89b0a227019c4e0511182be2b3a887c3a720e944360188419010e0d84070910b8ef62014388510984ea06d2879c78d21e6198a87bc433086a43dc75e510784b20b2a882c261086a1932881d0d92196167e0c3859e8cc309dc13a86611dbd44063be8419100e1edc24d4fb78b923eda87fc78321e6152a852c5a706aa0e7485250fd8aba157c01250cba1961e32234c46909bd43ee2338108a1f314cc24c50f78af23b7287ac447070541163b688008d2f17ac2f78697208943ce3e687fea1e3063c0df50758b02170a2cfc59f20e943be14781bea1db172c3055027824e409a871c5a90afa438a86dc35321b5) (ReplayFast.packedGroup 6 0x118687580e281bf03ec76281d31daa0e4405585b701be28841d58461050a118442c80fb072200d42ca834d1a6e0134048849306ee1e1440287b5092e103c81d908f0792141c2848ed914521764522446190aa216407d83911d6207248398edf08c21f7c4028737221219dc740446181f60e442ca90892276431c2f0856d1dba3b642d584390cca452214bc187069a1cdc3c281b506ee09c4223810881bf074c07d85b71d8a3b541c88a2107562164752804f031e02ac2ca834d052e3a04226837714721e3423b87cd0b661f942f081c3037a083406f8e1c852f074c07d8ec51daa0e44752804f015600d469b8091052e1e1440287b5039a404476f844b1472125c207903b1f9e13143854297809e03ec1c88595069a0ddc86c84471dbe0a5c08441d3815603ec762813103a60e141c58ebd06a610cc816905f0aae161c1638285015600d40988ec503a60e1407d838b1d7a10cc82f8587096a149c75284b10a42111c1a9902d09f2155c1638e811a7634dc75881c904ea4424503873d053e1fa4230871521aa137c07083b3010a0092293c04f082b073403642c7806a0134147c0912076009428383b307a1074e098828f1d4a0a2c75881d3050b077c7408d371c3a057c4d88165066a0b220e9c28f1d4a0a2c758813114420e9475e885303a600d407d8595069a34ec69b809103be439476d8df7005a0b241388289050a0b1c3c3878d100e1f343be873f21ba0d7c0db903b019a0f0410683131db20bec101822e858f215442c8035009a024401280fb0b2a0d3469b8377088e3f0c0b584cf0a5601cc10f860c851f013c8a1428b83a604c407d8595039216ec3ef88050e6e4424740804d012243a20e9c0fb0ada15cc87b40ab81f63b14055839103a6393c2ca834d051604ac740828f089a3af41bb835300721e1440287b5092e103c20d8edd0b161ad2145c0fb1d8a02ac1c8847d03a6393c2ca834d0b6e28841d5828b1d0211341bb878b0fd21c5489281df22550a2e1458edf0522077c164428b8072216407d8391089643643c38785100e201437e87b5092e103c20d8edd0b161052126c14900f502ae76a80fb0156074c09a824d050f16e44e0424d83be074a055c1d31daa04d42938ea51c9e3b141a680fb03be0934740808714420e9475e857300620a2c1438edd083e0d84518877b0f02129440287e9147e1c4438680a9015608f4163827102e20372145c0fb010e16541a683770f161fa438a912b01c10a1e76a813501f6215442c84591dbe18bc1438ee10c2e186c76d8ed90b56161481f428788b23b7c76a813503be03ec164828b050e09c422b8453088e28841d28ebd030e16542a381b7041a439476d85ab0d5e42ea2fccedf1dba18ac22c9127216109367628e4f03a6149c75281df026a061c07d8595069a34e42fc8edd0ae2198c75e8031083e0d843c187cd0fba1cfc3fb8a2114620b242528271052228fc0db8edf0c0218ac32e90c11dae18e42e9824d09ce3efa331c039074a42ba32ec62b0ae216541a68031083e0d843c187cd0fee1ffc31c86c30cbd17e676281d303be04d407d8595069a28842fc837714721e3423384a10f9a3b7c51f87ff0592285c13886d50a963b8435086e08bf303ec2188ebd1d8a16540e985271d4a04d472781df030e111c164827105220a241428edf08a211542a381b70bf228fc257865d1dc21b5450b465d8dc6190c16545f9841a34dc3008edb0c1a148c70e816b010226c22a3c03101f615cc1a68d3b1a6e34e469a8739100e1df41af8361076e0ebc20e84c11bee1f241e087d51db2204c2c2854722961a5a2a3c6350d821a443438a448a4f074c72780fb1d8a013c0e890ef1dbe149c76a8391089643643c2878b100a1fa43da8715092e103c20d84191dba3af42c5854704e20a348928e808a8f0744027818f01f606fc2ad85af1db6185c77086470d224532293c1d303a2013c76280fb026a149c1c2838b00da00e475e452783a6393c762813503a2013c8778edf031e03ec2ca834d0cba3a04043845921621e1c3c6878b100e1f343f487db0ffe1c540708271037606fc2d78edb0bf23b6c09a8edf0a8e149c51c465d83a2013c0c7828d037e16bc87345f99dba15c4315865d0bf2214c2a64547826a03ec2ca834d0862214c5038a471d7a195c2b985f90a99149e293876083a73b140e985471d4a198c758904501f63b541c881c900ce2d12822c0650cc5151e76281d30cc603ec7588ed50722393c2ca834d031e013c2a38e81010e113485983771dbe1e143c585b3100a1fa43da8715092e4494207841b083209c476e8ebd037e162c1a9803900d60daa2a3c04f1d8a074c33180fb1daa0e4472785470386404476f844b21b21e1440287b5092e103c20d84191dba3af42c5835300721ad6033836a8a8f013c07d8ed5072216540e690111dbe112c86c878d0f0a1f3440287e50ffe1ed42dd913b218e126487c85471dba3b642968ee10cba1a4435086de8cc73b547588e4f01f616543318ea503921ad4740844d21411ad607d8ed51d62198c75281c9138203ec2ca8e4f07223ac43318ea503921c5c75e90731dbe34dc33b88050fbe16ec2b68df702921ad47ef89968d6b00e41a9806906d519de0c380fb0b2a0d3439b8785036a06cc1bb8271041a111c0838e1d1a6e0f9476d86b50ced40fe2e5856a8cc7))) (q (ReplayFast.packedGroup 6 0x1f3439f80d5036e03860218e1c81ab0d54001804d00020e7c76a839b1d7a0e141a587f91dbe03ec2cb8e4f0f7a111c1c185ad1db6084c70e406b8b2e061c83381b4800303ec1cd8ebd073e3b541c283550006013469b827100023a940c785b52186070c03587f907063b7c23685930e2e393c80781c102d500061cd8ebd073e3b541c2800301f6165c3fc8edf04ee3ac400480d50362000438b840f082e393c76e80350122433206ac385073e3b541cd8ebd01f6000c3fc8edf001209dc758859704e215cc02680d51c9e00d40489027088e11b407085bb0fc61fa43dd8497081e105c14b40e184e2000c026900f02ba387413b8eb101f615cc69b81c3035605ac6fb8339067a01bc16089ed010608f413086570e0a3b7440384170fe618ea06ac0030ff23b7c1c2839f1daa0e6c75e80fb0ae60d2c1aa804d0832074c3c1877d0f9a201c3ee87b7092e111c32c8383218216b42fd8eda801303ec2cb8003024a04ac7278eb103921c5a001ce8101c20024001804f013a03542da9136801308840048ed50006013c7408049037e3b12110c0091daa000c027809d037f16d41cf901280133a0400480e180823872004ce81022e3a04001809d009e16d40048e1d1a6e057c8a889b08013000c0e8818f013a3fec138804f0b6a06fc76f8e81089e03ec0978e4f01c23af41cd901280073a04752800300123b5408b8e811d4a000c110828485770d8482e840f052f433476e422180ce0882145c4c105ba151c3e4422180123b54110812f1c9e38740438047013a0a2c02890ad0e2a1fa439e82bb008e027402880fb0b2e061c0db8213052d0886023809d00a2088415dc2811dbe16c48094221808e002476a81df013a0a2c02880fb08d601b472780391d7a03861a58573072e4432004c047013a01441cf800903be11ac35b40099c3a011c04e80ab1dbe0a040c38135013a0e7c02881df08d601b47278027007237dc0438ebd02be0d2c06e90a90dd61c4a001ce811d4a011c04e835501f63ac406a81c904ea0e1485387390e821cdc39e88070eda20143f486fd0f7e1d7c38a82211daa04641cb82bb1d7a00e414580e301c2000c004817702de12542078367076e01ec6fb428b86aa0a2a110ce811d4a3ac413a80fb0392429c39e87e90e2a011c04e80ab053e42dc11081311c9e021c87580dc84433a941108eb0852f056c76d422184ea281a06ac0d51daa3a0404e835501f63ac408c82211d4a061c2cb81c904ea428c3a0876d0f7e1f9c82085bb1d7a15b41cd8479081e125c145c447089e0a8476f4221813a01442da901300ce063c04e85b500a207340de822101aa3b547588e1d1d02046469b911484b743d424b41d3806242e206ace81013a01441cf80d5026a077c8968e4f021e44720adc5ad2025035607d809d01563b7c2c9839f03a6014475891591f8a3a92055c39f06aa118c150409d8156027476a90c901aa3a0407d80ab021a34dc01a809102b615c42b785731dba3b6475e843906a603241e48fce82b703547408091006a013407d8ec5013a3b541c88527015604342ca834d0b6e048c0e181c900da3ac41d5849306ee1e1440287b5021a34dc12d840f086e12440bf817b220e056c552425b86a6024401a80fb1a6e032484783c909fa142476c861b0dc63b82091c595052e40a484440d5813a3b5408b80aa813b03ec762809d07163af401c8353070a0a2c055810d1a6e077c331806d1d02005c0878e4f086640ac1b384b50192096427c815a813b048c740828b03be198c75e80d51c9e074c293818701560434762834d21ca3b6c6fb8e1d00de027440387390ff60b247278df7029238740ef8527030e02ac08680fb1d8a165469b827105220a240db8edf041a020430686a10cbe18ac76e82cb04b605548948a58813b00c43be86e906c20274005412381aa393c08780aa81ab00d4055810d051603547408091219e3b740ef80fb1d8a16541a682c904e20a4476f862b024643cc1bb4123806a02ac086828b01aa3a0404890cf1dba34dc0ef804d05920a4476f862b051209c43318ebd1bee00b470e82a508fa026409187191032205c76280fb0b2a149c87281d3030e0d3469c844708aa3f0c0b58525095e103c89087830f9a1cfc3fb87ff036e18e432f82110d861aaa06ac0ab021a34dc06980d51c3a016c0af8b0502ce14a4163c5250965035614581df03a6149c0c380ab01f63b142ca834d225a0e948728ebd1db637dc70e815f005a0dac06a8ed907820d7c3bd88050dca0b1a1b5c0fb0b2a0d342ad854f0b5644142fc40d580de0d3406a83770f121ff4383836b010503560c3834d01b6035485486f10f9a1cfc0db836b841a43b2163c785215203541bb428b81563b1407d8eb105160e141c58ebd223200e41a98eb1021a10cc1b583670aae161c16384768517149c75880ab1d8a0a2c88c45478faa1da2293cea5009e454a23bc1151d01074e07d85710ae63b742188ebc837f013c0e890ee81bf1abc2a240ab815603ec7628595069a074c76a839101be04bc0928eb11d0211341bb878d0f9a1cfc0df8ea508c3072488441bf809e063c07d8ec50b2a0d340e98ed5072202ac06f81251d0211341bb878b0fd21c540e684770b6606fc138846088ef074c76a80fb1d8a0e4405580df024a3a042268595069a0ddc3c587e90e2a04bc7588edf04f2) (q (ReplayFast.packedGroup 6 0xe4c760469d809a405434e80010e3201b409587168e33000434e804d202a077c38bce1707be3aba110c5ad04411c56759838f1d5d1c4e710838f1c351c4671083951c311c3670f83991c411c2e86583668e0f0ef482446f1871e0e1c76046ed876e0ef41df8ebb1d961ab62c381b08d3b013480a86ad215e01b409286ed0b8a1a72351c2a504d639346fa86a31d9d110637886b507be199470f8e0d0b0215fc2988e190882106464346f19c363b1c7268df507c614c40a48ecd155a19941be857f190e106c767469da02a000434e86a98d4a1aa234ec0010e0e1a741ef8e151c4237bc70681c902921bc234ec7070d3a0df40ab850705260f7c70a8e1f1c42383470c85a1039201ca383cea31d923b1c7268df5039214c40a486fd96861bc635b8a5e8ddb000434b869f0b021994354c6b50d511ab60e686ac8dd73fac33646e781223f0c08486bd866a1aee2928fc08d73124c38046ad8386013400086ad00ca08ac35c86bd0d6a0f7c30683f70dd6148c3738def0d763832375c4ad143e313c08d81790566383455680c518111ba627e831320f91af600086b507be183470a8e1f20e614c40908e29143e1abc2a146b9a02a0004354860d0d7212cc29186bd0dcf02447e181090dcb0cd47e046bd9bea393435dc6b720991ae6763812114411ade27e81568d6b0f7c1ee8e248d5b0784026901500021a5c09686ab071e0e1c76084b11bf610cc1be904d1ca51aae00086971d920e5475d84b11bea10cc1be904d1c991aa670d86a787c63b3234bc6971d8e0e3c77146a5844616bc0de46a38292092c545469f8d3e3b1c1c38ebe8d3f0e4c1c68eba8d3b1a747288df91d4e3b8c763814903920e3c52f469d8a621a5c5a18aad0d3a072472981491bf51a7672581491be51a6e29684b28d33394c1c78e4c8d2f0e641c68ec88d2b16d4110468f8b4e0882346c67920651a2e09f8fce8d0f19e47f346778b2e4562335c11d223519962d1913284af0d3485840938126095a330c6792069197e33e903c8cbb19e4347419b830a066a0a9c13902a50d761a5835c82c704ec0b141b7830e06da1bbc34d06ed196633d86a68c7319ec356461b8cf61aa230bc67b0d4917ee33c8fd48bf319e434545e18cf21a322cfc67b0d55074e1cb81d28adf1de4392454d8ef21c7a1e4c7d50791152e3ea87d28a8f1f543cf45278faa1e5a1bfc7cd06fd13063f88794892f200c3ac43b5901a0ed21c1c80d070512564068790881b206420644938fd21cb2248c7fd0e5511e640386fc870320141c044778fba1532237c7cb098111563e284c0886f1f1c260440d8f8213021e4c7c909810ed63e184c085bb1d9c16e43838eca0b72005c6ed00150e06372800a86ff1bc4005437d827e3f7a1b6c5ad06f50dae27e907a86d3127484f436780964382150c3550541069e0c681a686cb19f434e43618396410a1afc13f1f61025e0a18096858319fc35c42bb8cfe1aea15cc67f0d7906f60c781bc852f0d5c1da4155827e05520abc13f02ad06960c681a4834306340d041a3831a068a0ddc18f03750a4e1a98366850b0d4c1b6425b8cfa1a6a11dc67d0d3108861aa838083a3064c11d41c186b210320cfc18d033d059e0a0816682cb05040b241b58cfa1a7a0d9c30f1f9906c61a9836882d70d4c1b240fb8b6211ba072c3370cd5035633f9038813b0d4c81140098a0a3f72003c04500963852000c0011d8a02740228e1c8007039401240018002000c00381c11d6242f41cf90fa800f38740018ea501f603540e48eb1000e0e6c75e839f1daa0e14000810d009a010c08e8e4f001209c40d58df7201e01bc016815d0362020c381877a81ab03ec003839b1d7a0e7c76a83851d4a165c000810d0e2e410472787e1100e1df406a8eb1036200b46fb40d5873e3b540908000800f3a940008355000601341be837f08ca16b476a8edb02423ac40b581c308d64322000c001000601347e2800106aa000c0268ea506fa0dfc23285ad1daa3b6c0038eb101aa05ae70e8003025603ec2cb8187009a010c10981b30e821db43f390411d7a00e4070c1df00d9001e75280e11d4a00041aa8003009a0df433080fb03920dfc2d68edb08ca3b542a784470ff23b7c2cf80070e820e5c3b68ebd0f7e200423c854b081e1a8435184951dc214b437040d5800604ac0268d3701f6070c036846b0072393c75e8df708320e5c0a48a1d1fbe2632039c3970e2d0006001839f1daa035475281c11d6205ac0928091006a16d400080fb07363af42b9838506aa01343fc83831dbe111c2c980730b761b9c3f182b90fd208f43dd875b019901ce1cf80d51d4a16d40b58003009a0d5401a818f012200943fc838308da34dc69d81c3036a3fec0de8edb052607cc3b0821d00e6131c29e80fb0c2e184c7708ed90d2a1b7a0e0c1d1227906d60c78003009a070c86b416b873e3b5406a8ea50b6a03ec1cd8ebd070a0d54001804d1c9e10640e9877d100e1edc12d40d580020e6c75e839f1daa0e1406a80e10013000c3fc8edf001203ec2cb81870ae645647588e1d1bee01bc016816b088e06c43c187cd0e7e1ffc0db854b041a084c350860d1db506c60018091006a03ec2b9834b057505ae07d8597030e0d54001804d07063f0c2d6815d1db6084c39d81b681ab03ec2cb818700020e6c75e839f1daa0e1472781d30f06) (ReplayFast.packedGroup 6 0x31c81d82610875026e028834b0086061c1f18181201216b472b8dfd0062074c037877b0efe0e0437f825f01360fdc335469b8a620474335408b80820e6c028808b00011a6641386b7109d1a5e379849a8cd744040e944ad8b5a4022163c00100820e141cd805100860f8c0c090090b6216b47798ec3058e3ada229c067008111060348040882b0cf42958fc083ab0f8c80485ad1d5506061f190090b5a3b9a045c3e3201216b4761407f80de00b43954041811601fc02780410d2a0004377873a808301fc0278695008200040c0806d004e00e401a83df1d923aec6fa8151077a01bc3bf86ff0eb201ea0c0c1cd00fd05460168706829f15e48a3407f80fe022e0458e13029e010451081171c3e1a6c6288c8f02e60602053c61d1c4501fe020807f0e72053c045800107be39fc6978ea302be029c0a881171d8e12cc0c0c75b160905464d389df02ca06ac19a89fe814f0544053818080ff1ce40a78041011600040ef869f00fe0f7c75783f7022a287c3ad89a6830326ec5a080d9159d05464dd8b4101b62cb20a7c041000206040a78e15009e1a540a8871300720754036414f8302000420a87371c3605440a7910f0b461ad20a7c08b0302384c000814f082a1cdc0a890db1c1a386c2d081c303c6385c1b89134882b1c4c7108051044218647124181830210540ea85c4882b060402786950082000437880390829092e01c8581036106060c085c503c2060639c80010302022c020814f04961c5422086f102be0fcc1ef8ec908a61d6c258913f06fa1aa222bc4cf0a81114e37884ad08660df434c8759021e2652125c24b08a607243924453888209d4220811502be26dc053899c8303077c0c0441d8b2e1684764424b9d460e3c754418180021ce438a804100020f7c355414f8002053c3868e1f0e6e0e3470d41618b4a170a0a7c0010e721a5c12585810002053c34b413786ee02a63c590170931029e19a816480ff0f7c0af8e7e80e308dc04b4041821a022c00081370cd604c409a87110e7201046738ce31bde38647098e0d1c2e386c03887691c4101c60248149010e0ef401685950e0e114c22b877f0f021bfc248900100f601fc05480a707ae01c4183841d048211bc3ae834102c20602020c0010e7201042a4c3df1be90106000808b026e19ac098810d0e221ce4396834b0d3e0104037802d077a0f7c7268759010e01ec37d86ff07021dfc2a490528e5b0f7c75d472b8e5a1c1a388c72b0e221cdc0a8472b8e721cac1ef8ebb1bea1d6401683bd00de057c03d870109260fcc0c1472b9cfe0e1c73e466b826e022c000824b0cd637bc70c8e131c3e1cac70d8049089a16547108001049638646f783bd18fe387c3b085310afa424c6454595805a165438390d106ed19ae335876980ca17123b3c4f9079a1d96267853c8ddb073402786a48cd71ce4000813701161a7c3358035025e0f7c0208ebb1d9237d43768eaf005a1c1c037815f0ef61dfc381860f0dfe020c230807d041a3a8c0fa81cd045d19ae000808b026e1ce434f866b0ebf0f7c763466b87be3aec7648df51c9a00b438390030cd51c5e226844f1da11a7e1ef8e7e8cef09d40e4806516590b1e2b9867684971a7c028868f0e2e3afc1ca8ee2826f00e416381371bde1d7c09881350862383470b8e2704d605241258a8b06fa055c28382928ebf022c09b82c70002387c3af8e210b021d8639b8e1b0002199435a475f9c2604343958e1b009211342ca83770f16405c29884988e57384c1508e29089e323209bc1370b02000439b814f8cca1cea09bc2c70072000439c8137026204d421883df029d1a8e0b384cd0e55053e1358df51d5e393476786ed0d46092c0ab8507180d04de39c82c70116000409b812f029e1adc3ad83df1cfe1d640af8a528eb714940b347599bea1d060a48e4c829f0004163803907be37d439e814f0dda055c2838c80829f37d439e8e4d02922ab209bc0010e7204dc0278065029d04de01c808b026e10e40008739058e0f7c73f8ec91d5e3a8c767804104ea07242b8806a8e7b14c4763473b87c60f7c766443988723f2239cc05120291cde028868e8e5705940b382e905d6133c353c09720390b1e891808b00021a9c028804f058e1c4a353c10d011600043538e210e1a1c4c7098131026a10c434a8e0d1c2e389c3d78e148d4f01940458001202a0b1c3528725071e1a9a392c3df1d911c661d9901a8d530e3c6fa8e4d0292296234ecd2f1a66137a220ce83071e39fa163c697026a1c54098810d058e0d341c780451d0637ec7548e5304ea021c0af806f0052061c06e826f00150b1e0868e7f0d2e3b2438a8ea3026210c472687af1d9d022e395869d001e1aa40458035000201340848105066a1a3c7e08525058e1102354c04d01161a3c34e8039001e000434f812d020a042419a82c71f81054670d83871c31022e34e8039001e013400087250e321c7c395810502120cd4354808a829f0f7c1f186a51d99022e0ae80350072009c00080891bde386470683bd1f82130c267814902ae0f34555408987be0f641f08ec91a5a34c46fa8ebb1c9a3a8c037834b0e0e061c021877b0efe0e0438186ff0116022412f808302a2053c107821105151cb61c0877a8e57017434e4719809a1c62392c05f0d391c7e02690148e334054378c6f11d920e5475d47178732)))) (q (q (ReplayFast.packedGroup 6 0x5244dd898d038e055477783170626060601b819e80d700ac73b8e09029200bc08d806b03b20194777898d048e055418989f080d700ac73b811b005e39242e28f97039222dc4dd88b500ae017409686a322223a82017cf7b070a00bc7c78399071a3e5c8988f60805f0e140158e77005e01ac2e28f9680d70e141c783951ec23d1402880390862198c0368fa31d42043409a87af1e3900be0158e771c9207840ef81d91f2e3c747778361005e1ccc37f8e09029201bc1fc807a8057392401a806b1f1e04c40c08f6106aa01441cf806d038607840e681df03b23dec7048f971e063c7477780430aea00ac0ea83951e8a10e42198fa320be0a4c1248557051e066c0e98ea083ab06047b08051006a01ac7c78131073e01b40ef8f1d03c23e5c7bd86191f3e08842328ea1022a07520c0c2091c9101ae724803503023a84092806b04233d84104c3df1ef501ae026847d1c923dec704813700da070c0f081cd03be07647cb8f031e3a3bbc1cc80430b2e04842ba802b0296283403587e1054e1cc40cd41379ef639241c2839b07423e5c09b81a883033dec0c08f971c920f7c7b081e580a2437a0c0ce49022e11f41cc818107be3d820c0c1d51c9206040d4cf030dda0f8c7cf418180a206041cd8136830306a4069803508d601b40c08f1c83ab034c0e681df00ca01a4781829f1e3a09d44ff41d38e5e11820c0c29f0ced053605c83130a0e3eb20a5c1d91dde15d42dd41379ef63d147c781370ae6165c2dd87e11ffa054470441378386071c0e48eef1e3a00dc34d8e7704ba067c7048e4903ea00b403783bd02a2401403e4107879e131c1ea40e38ae644e40a840df866a0a72043c42f085501fe02490c4800f001c376807f0002021c35a8e1a81bb1d2416e40cb812240aa054c23304c9029e2d981bc81371dfc0a8409389261c22046c5590bd501fe0008007039a013c352807f0e75021e003807f809e401a020c5ab0dd5002e2d18084800f1104020800b074201fc70a8e1b000e168402083a11c360ea470f83850002021c709844d011a026c1bb4087800201041d48e1f0a620e9c70c83a11c360e1402680871bde00b41de80930242047470b8e0d204e0a247e186e705223f0471484c3099e112c1e68c9e812701346728093081e106470680350dce0244064884d10a2289c2fa80248127126c7fa835c810f04340928e0d0062106424d86b50f6e3ff4043914680ff010400583a100fe024c751407f80fe024e1ef8000811b14c408b8498811700c403783bd049902162be85be80ff010c0c3804100160e9c1d083a908820e140008ec71d760184033805b0e7a37d4037802d077a01fc0468e7f022e1cec045802d06961dec3bf878107021bfc80b849b010a097c2078147019102367e186e70122042419a8fc10986133c1e68ca08117414c043c56d20b501fe6fa802d1c9a1d6420c807b200a0d72005c44100820004045800b00fe38547108e1f1c36107400383a51c3215cc6748ce5070a021c6f781510ef63ff430787e10c3a422435a8e230392385c16482cb04e208cc0db820d045e1834101820901130cdc17d4087821a04d488981c91c2d01fe005808b0082000404983ab010e0f7c021841d070a3b246968d311d76029c7578135011239fc0af83d907c237d4037815100fe1dec3bf808f011a1c0c37f808304be0844107814b029a0a2a03fc34b0086061c03f40899d760d2c7648043083a01346fa806f02a200b43bd81070e761c0c04480831f86409c10686210512183476986b11f81029e2b981c90b761f847fe81510a91024e1d2875e8017022c220804108fa0eac0058e151c42386c20e800700820e1400085310126384c08b844d026d026e80b878a81270134000853100720d4c02083850d6a024c70b812b1bde026c08e8e0d01223f0c81382891f82133c2958181014d026e04d8e2921b2112c054409b852216ac8138109203e38340428e270052052420d8696812701040e481212225002e04580010016021e1ef8ea280170104045847d0756000420e809b0e4a114c021803908fa01041c2800107c60f641f083df0e7634bc6968d311a661cf40718e7f022e057c6fa806f0016021c3848083041a024c38b8a370eb626b2049c5ab0c3a43b47654087822e11f41378493202e060c24c849b028e052c0a68717089e1124207809301960ed423780c904b2206c04280dd04e209fc13d80df0eba18e42a181e5148645044d7400b82be39340438e4d0086061c6fa875900de00a40c186990926002a071c3df0e7600e41a9804d01c602447e19027066a3f04267852b0302187476541818b961834303821f0abe4072071c3df1bea01bc23e873d0eb2393408e80290d32041c0c18729092211e43dc807b09360edc1df80e2820f010c0c3815d01020414083808504e20dfc39f81b681c7103c14285870b16395420d8eec818f0b8c83e409b81160004392808b0882114c00083df1d5e072409089c081170004028808b03aa3852045c0510002022c7108619095a3892023c04708c1022e0208051073e0004163808b07c640242d68ee4811701041cd8051073e0e14000808b08a6026c0c0804307c640242d885ad1d0a3bcc6fe811702be0a0422781512216038a04dc05106aa026c01a902701223f0c1448fc12012133426184cf0abe009480d82e320fa) (q (ReplayFast.packedGroup 6 0x205e2d690ec901b15f42e04803901a200c1c583971b1920366b78d7b072235da401c8031b1d201e2aa85570049201620b895690070e246da4801871e0e546b747ff8ff6050444a87fd82e224823fdc13f0282218443d817710dd109605184248ff304fc0a08887106205b443147f7828605141a9803900491fce1c38d7a8fe3214443d816d11491fa60c6803700491f9e0b084748fcb2e0c534817115a91f8e2d186068fbb057c4bf47db8286050423281048fab164c2dd47d38286051487e47cd984a1b1c613446388c60a7232fc501062a197a3e5c44b220643623e4c6830b9e137a07fc0f901fe0092320c35306ae0f2a31ec63d0c8215aa3e3c3350a5204040b447c58a1a1444638455b8ab6153c32640ed866a03b40b247c38a5203bc0b347b18dee1ec23e0c52901de05a23dfc33501fa05923cfc24d1f591e46288851316011e2e428878982ee20ba39fc82b02ee21321a1cb0518a205cc1a18a20879319e436883c8884b13b431b865d20c61092335c31b04b510961ff848308490d0e58283430cd51ca628487288e5b14243c845c786021cb212ac5c704a91a66284879e8d1f02ec1be466186261cfa1e7c4e50a9219821a1cc51160a1a641e78c950d1e2c141e7834309fa0c9429187b30a7a129c6498b8f0f110d0e27e87850f6e0d141a18c950a461ecc29e847d094e302c5c68c8d192632242ed84ed07fe18dc2f0880f0f4e109404c815687930f242f04297804a159414b4411882210323c3c5db0e250f3e35084fd079e323429084a31fda1ee21e7cb050f6e302c3c583cf1912056418d878700ca0ac45a243cf8a3e0c941e786530cb630e414786b705c20b7c092829c879f1edc60583cf1fda324a1e7c6c709da0f3c38447bd8bba1eee1f887128f0f2c1419287b70d1e1e1a3dcc6db0a7d1e2e582878b0d321ede27e8fd08c37207430d479f81721e423c5cb050d1e1e2c3d984fb18a20a943cf87910266150c3608c95064a0a945c687b586021e5a3cfc16f14d62a2c55883070f3d1ece27d85230dae15023cfc3250d961e5e1a3876f0f2b3ee433b479186363eb23c6c0810c0a08623c3cc93171a13f408587870176055a3c5cb050d1e1a6462884fd211a042c15284a719260c943c4cb8d0f0f1b442ed83470ee23eec2f084ed19111e1629084a30a791e0e31b82528efb065412841ff83ce177403c81fe8ef3079c0d582148edb079c04082188ec303ec34a829a8ebf3a6c0af8e448e1f1c3c40747598bfe1d46198851f0b3d1d0e11f87628e7f02e40aa473d87f6149a39dc58903450e7619686010a3a0ebc040839c87d302041c0c21907020fa22a6c30b07aa18dc2a688150e551cde2f086fd90123ee437e473389e2178213dc1e704f51cbe3b1874303f906862c481a08e471c8c3a8472d83ce07fa395c5df09e21972394c31b1ffd1c9627886608e430c6c0ac47178c6e11b238ac34705aa094a389c6cb064e17f4388c51b0a4d12c621a84b08e1f1e9c21241b9837241fa386c3270c3519de28d86768e130c2431b85f88d1f1a3c58247078bfe1a32381c31702aa02b405b907d098e015c012907720351c0627c853c8dfb147419886768df70ac41a346f3846609a2377c5e90b651bae26783d08dcf0f3435ac587222d0f261e488128d570d1c7e985e08d5317f429342dd85ba0f0a34fc3af07851a6e29186d70a7d11b6184846d0bf11a5e2c581b08d1f1a5c62883170d1d1a663478c508d2f19ac628828f0d1f05bc55746778bfa167a335cc8f02ee3142312c51d0102058a2fac3af07d116ce3b283d08adb17fc29345499026152c29a45278c4a167a256c5251f95126e84881fc89331d3c10a449386721aea248c79d07cd11be302859e873b0e741f4446d8b8e094a230c59f0f3a0fa2229c81109820f1e1d783c6818b03147d6444987922082220c3711e5510e63d38420885f0dc47b1442b8852137a20ec51b06e2196c24083ff08b50f8632d861a87b308c43b143d5860e13ac03c80a502a50f3e7f2861a87473fa42d185c0873b1c840b143818ea61e821bbc7b310410d762d8912e85bb149c40942c79c82057c74c429f8076067a147c4fd20f90a2e2c1803703450a261d08736850b148c15d414f883e053a13fc5970b7509ee3b1874303fd098e2ad911e84b3163c12c41a58076163413181a484eb1eb422d426f88da402212fc58f007e0a1212cc03f222d093601e8438844309740d2421f80a61c3a108c5a70b8108262c083a30b8507562d3839d0b85074e3d384548353130c23a419b81d2025a0a5c04d025601b209bc4cd0a79022e0f1806c80d7163c0d2402f8ed61962015c58f034500a67248f7b035200ac73b8e4900d63e3c7bd8e09023a052429883df1ec200bc09b8ea10052057c3808493030500be724802f02963dec704806b1f1e00ac73b811d029214c41ef8f61009a04dc0148701202e1bf4045812b1e3a072424c8f97088e1a3a045c98d0d6e287a014c02b1cee38240148e4900de05247bd814b005e022c03d8f45076e00e404e824b05263bbc7cb837d038e297a03fc07f089a440a0a5c02f005639dc0e181e103be07647cb8f1d1dde165c1b09025029501ae724806b073e0842035c02f005639dc7bd8e0900d63c740ef81350b8a3e5c0cd810f1d4242bc33180371e8a041c77783bd038e2cf20cdce771c12) (ReplayFast.packedGroup 6 0x3ee42cf8659097a09f43b1473b864e15b239ac52b067a0aea378cfc106851a76283907c86cb17a41b24437806e076439d42d385a60b4421b463d809a024409281088b83161485f4595883e093c59341998af606622bec8011b120e2c6b941998066066226ec01b20e1066682987350331136609f8141096b05f40bb897e874305c44c542ed89a60bb436b82b885e700ec39d41d5807e1cea0a8c7f50c75040e2dc834280c7070c0a081d5074205441a18103031e013c3fb810500c616d426c4063838607540318103009e05440a08343020a12d40c787f7074243c417984d988c6072c400800088c71fcc6d142f3809e0bb41798463200d12d60c7804f0fee3f1440141058b522032081c1510742070c0ea80630206171408241518742070c0ea806309a6132c0a881030b2a04120a8c57d009e0e141d081c303aa054426984cb09b90546376804f070a05441d484a1000e20f40e58da28743018c0e1814109b21bb46b583a1096a0d0c2be8d5f07ba35822bec35500c2214a25acd67009e063c3fb8d5d05da0bcc25a83972186401c6b2846388ca118a1d0c6ed0afa16a42e08ceb074220c46b044d980c633ac03181c303aa040c6b3857d09a6132c26c86650b2b0e1402d83a909bb14f40a844d99ac20f8c6b544b59ace357c1c58d5c82a304fc413815105230a440b7817710f50a463fe886e82a304fc0a08113912a21840be88a4820b34fc0e28d528207040c0e581c91a4d040e69481c71a8d018e0e184d309b2050408181350256044c031818f21de1fdc23a90e300ce1a544264063820604ac09a81c309a6136403181050afa0e843f38288820b044c03183550fd2040c09a8151052204140a0806706860e4c1cb8da28523044c0818135027e134c26581410fee14f40dfc96510fa05c4453415193be34f2082c9211a91018e0898103038604142be85c500c61f4c2df41058206019c081812b09a6136409a84730226050c0a28141020a0d0c4018cff000e26344ef838d1375044e02b8102820b05046a98d4b1aa20e441a141038226070c0a1814103aa06fc68c804d020a040c148828d088e09c46a18d27199e12d469f80010c7a172c26e87db0b5a34f41cc83430736181c69586a121fe054226ec44709ba134c26584d90d3a11c41c7804b0cc61654695463d89a601340a08143020a132c000863d0a7a128433187db0de20d0a31ec0010e7e1fdc41587fe837f06fc08981c3009e01440268ce11a3634740e38d2100160f9469141bf8386044c26984d9096a18f43ee81bf05220a3440384710cc6206425083850f16209a40cc141068626ec4f887f38fe6363a403c113038612d431e87dd037e0a340ea81410fb6277c403881900da0d0c01c89bb0726248240cc1c719ae277c26e813f09a6132c0a0839b079a14f44dd8921077a14c455a8b0702da289a403c4dd09a6132c6688d53100e0e6c1e68d4d0a7a35241de85311941201e0a08343073235320dfc1c309a6136469081c71a3643bc23d81bf08e91f760e1814309a613640a081031a42071c68d90ef218611ea31ec1430282041469081c71a36401c3768d231a3a0f9467044b58afa17142df80610fa5075601b873a8227070c40381130aa215642e5800d006a00e40a0806106861704809880310320754418810f027e050466987dd19e508462be821083ab341c6858387072a3424687857d03a9044e403800d006a00dc01c81c309ba134c2658061079a18f42a785eb134e1a442a085c505960b2432f84b510f216c4877811290f3034c17682f3028221e24d3c2e505e641aa43cc2a30b6a213640183428c7b201c01a803703860b94179863d0b0a41aa089c11310f118f617282f30bd641ac00880130c7a0b2a403c1c309ba132c4d3884d00da27fc50e83cd100e17bc11481c300da1f4c50e81bd143e27fc40384dd09960f342f5806d070a050c172813f09a60bcc16588270a82425434880c904d9287e26984cb06aa43b43c588190a7a20c41d489bb0001201e0a18145100d287626984cb074a1fdc29e873e93ff050c0a285630aca0092426c051009e269c0e184dd09a6132c26c814100b6171442680010d3a34fc1c78342909b05044dd8343109a27c41ef8d8e93e3071c1c78d4a93bf36d40e38d50937735340e38da2934f070c39d48b78b56182a3eec1490fb9044e26c84cb087a134c0698473116e24844c681131a7a071c6da498d9b1e071c69749219a56071c6bd48b79a1e071c681473b840e1cea43cc4d9099610f426980d308e635446a58d491a0a044e2268419022628ba3fcc7f91b4d214e0a18145031e015401247f98ff233ea3f4c143028a1fa23fcc143028a21e46ab83e307be37446c983550b5a014480983a11b820184012818d1a82214c03481c70ff121e637683e31ba121c625584a306f5214e02e80670fa6404a428cb3714c605bc568484f89ea0c3c2f0484d99ee0e3c678483d903220c61f183df1b2d20ae41583e319ee0e54676482b9b8a0e546c04827828605140a0834300c2019c39f80248fff05043ff834300b6019c3fb873f827e050439f886b104a05fc43c47ff89ba050c09f84cb028a05041e6834300b60184033878b004a1cfc43883ef10f11cfe39f87fb907a05b4448473f82f21cfa3c5c1410ff61ffc0bc878a9033137426984cb09b233cc67e83dd19e1))) (q (q (ReplayFast.packedGroup 6 0x362a6a9c54f0cd935463418681031a0d4c2c7856a8e1b1b343864d4d8ae60e2c8444d4b82d20d0a222c04d006a1112123c247049239ea2d0c5a120dd35261278e589a8f124c3054d4389aa131c21d4d419eda3de420b8f328e6713fc399466b85fe176c3354d3f846231023b5c2a7068d1c3e33d81e70ed6136232cc7090c6e1c3a237c32f08dd09be27b865880a7014c13741238096048a1e4c30507911d860298760976b0cac5da4d3d9a7a21840bd882e9a7b05c40ba88289a770c9c1918321177d34e60ba88949a6f14b469b419b815e066a69bc291112a05f44304d3582fa2bf258ac5110a26143458a4d338bc23eec1938d318ee20d1a697c315036934b673581491c091cfe0a0873e8ffb0964083447b8ffa3eb2205c3590ace1574337847a881316242f9419b8812066a134c40b04d134ae2bf858304cd319e27384e318cd34a632d8c6c995f0c0c1808a7298c332bc508848718c132be245847f142528ce6948a33090e32ba694c48b08fe28ea49fc4e509c624fa693c5050795191628383ca846b10f421f86450361066e11a819a9a471ffc690c1711a3b05dc55247ff95fa05f452c442d8ffe121c2478c8c885710b421544b5896a05dc0be8a4a896b2b340b88a5c874312d41d084b5134a05ec52844b582fe12d21d0c17507411fce01a87f300d9342657e8d0915a5346e1e08b8a94eb0c0c180830514e9022633f82330111340e6818a3908fe28c268cc235015e025a46cc301060a2362687c4e709ca317a685c313027e1f767f087dd05f534261568af09a0f285c2458c649117226444587251161341627384e509c632723ffca39090a2882134c2690ffd340e243848b195933fe286845a99f7121c636401d802a007267bc5670aba19ca679c5031f6533c62b385550c9933b66ff81491cb533ae560816d147d335e01581a1020d334e26c8fe50e552cc631a8cd2852b08c466b421d852a0872088ce2b1c7e044471d4921924231d2154c2a916622ca41538b3690570cf409f867f06363f8441540b7816e0552031c063041533a67ff85d10b15339e0ca8b3699cb04e409d8a568c9f16143274ce38a0e02dc0ab4a8b9f8e0f8238dc305054e1c240a9cfd320b1037609c871b01ba054a311c2b118e5086e1958a8a83ef0c1c0fb8249047e086a129c2ff04a5166e2cb859b0c452eee5d782a71775338618285e08c6716c43194cd783ce0c1c1c1465d86121972669c09904a509163a28383048a07f2668c5db061a3eec66884b90bc133460f3830d0cf21d141c1823f10191f9e3f38ca30bba2e823f3c5d90fcd0d9618c83648483090460f4ccf86320bea64fc5890bd50f6619483d88c6318c43244c8b8abe1594303446d8c6e13b4051846c9517145c5454c878f8e31aa640c3090e5531fe2fe860117d5313e2a786089883036c1414c07846e0a723aec321064e3112120cc73056628fa0fdc5a70ad50376123824101ba07ea38dc3070e351c761538c448e371c6c38e87630e920b6c11f81fa8d13035439a8faf116d0a0e195865b05060f8210dc75d102a1a2210bc21b05ae085a3c1c0a50f052fce27a80a50e2d01ae1958676807f00fc03542a985522fcc1588c3085530aa41568bfe971f133c7e04b8d864e19da5a0c30103f92cf62d78606964f00f41324643862a190c28081b48347068c01b82648fef1fdc6394acf83e61c62202c49f080a2ad61b1900a956316142f64aad8fde188a555d0910d11068e132826903452a2e32d86388ab3101424f84ff06c610ea07ec5590bd903de07e80f7004929ae4268c7288c31184145482b8a1204fc394882b0b96035252fc27d0edd09a6132858d04d11cfe119873e94a713c42ec865c84fb0cbc3a5827c944f287463949df93be029c14e4a1f89ae132421e4a1d8d9633124ffc52b1fb11186130872c8373146c23040f181e206e2415c67d0e6a035429585ab105527c62ae85630c0d277e1198298937718147d449a7862203060608154931b20247dc83e0805f09cc017420f9ada373c0e58d44805f0ca413b820f005d24862ec8c5a914b013408448798a2e1362429c4831fad21363688cc2907b08d4048826490630c0c1808a708ddf0c44377826490573f64068446f8a3611ba413c1930fb91bae26186ea90331a0c0f882fa84fb09f410a400381d6000a406c5db03ce07f2403c467095d200e3a4871c8eeb2d741568c408a8f151c3ba48018a563f2a3ffc64704d11ff605980c100491fde62082af147d1fd6191832515c51fce05780248fd31fbc3b947e78bb62e4a3eec23500491f6e27f83630e671ccc21d47d3864a0c8457747af86460c845dd401d803a04223cfc04f03751e2e295833d0d7d1cfe19a82fa8e771d242e340c586260312399c4d507951cae2ec87328ddf0bc410540df8466037a2b6c32f0ad912f636484bc8b171b2c39d429786ae0a5a2bec4fb0ddd038e1c780e282d7162c0b544d9865e11ba231c57d08c510961848424822304443d743e186560f820e7c17f09b104160e781048e1313b4384414f8062053a137c5ad04dd1a6e186872a818b140c062425789f61a6a024c04904ad19ae7ed904a805700fc015428b8a1219aa0eec1dd0515092e1d3824a8d2b015434a41a7807e069a354c5ab0ce5196629284a70a7d12f628883f70d510f8628b83e082d705ac283879e84fb) (ReplayFast.packedGroup 6 0xde2078036806300c40054029801600a4018c3a51af100a60058d51005216ac2d880e303b207540ed4029801635440ec809d09a2135c014803116b22d141bc84708063076400580e3006235e40ea839b03b707746ca4031830e00c4071800b1aa207642d781d51ab207246b4402983b6111c12f802883b7076400580e303aa36e20c3c25d0016163c0ec84c909ae076c0c3425f80160e6c39c402981c6002c0ec81d51b2a112c014425d806e002a110c62b21b241e431d403181c6002c0ec8031074e07546e141dd87ba374a071c00b1af20e9c0058d7704be35e433e867f01c613442648650830f00ec21f40e38db2187430f8dce806f35dc12f40319af2002e01b800b03f600c433286830cfe33746ca861501c500de018800b006e36440ee861d1b2900de0c3822103ba336413f82f3006e07746dc818d0d021a0c1aa8dd30b5a15ac2c68dd5082e09740188665077a326a179c3550d061a040c68d7f1b0616242d6856a84ff1864018425d83b2132426b8a1f034a10ea01bc037013a076426882ef073e42bc6a54221830e199466e8dc2830f0d540188665013a1a0c34084c909ae06340c382211afa371c1dd85ad0ad616346e4825d1b6e10ec20b8db709a2132429e85311931097626882ef073e1bc2110c61d0061061e30a8030829f19f433f86da81c71f8c6cd4055a0ba3fbc82040318cca00c466e8da88063002c6c581fb1b4a0dbc0188d630016362c0fd8da51aea15cc04e86830cfe16b41108609044633546a7827f199500c60058d8b03f636940ec80311a9e015430986a51b5900c60058d8b03f636940718daf006235d40a7854f06de1a0c33f82290c11053e0fd8da50b2e061c2b9834b06aa02740ec868309b61a0417c84d109920634319803b0ad636c468685ad0c56053c7db8dac81c7002c6c581fb1b4a0d543418681031a16342b585ad06dd00c63328cd501c600c46d4422183921bb46a740e38d0619f420440319aea19f41e08ca71aea0f042ed8b948017038c66a8665001600c407182f31b4a0d9c66e82211b520764341867f08320a7c12e8d630392353c3098b3d1b5910661e08daf099219f426b8d0d0886107c5c885db19390dbe3098dac8443038c66a80e31b5207d401882f31b4a15cc04e802d0782332c3bf86ff044233d21b3c6830cfe33746d486131b5a2cf46a781c903b6358a179c66519ba160c07180310cca02743418681031a36a41798dad0b3217241b3856b0b4a16a46d88d4f19aa061c2bb834d0cfe0f04665877b20a21f642d0865519510d9e0718da905e636b401886650cfe33541e085fd12990bce34185a30cfe181a071c6830cfe038c3f182f30cca337433e867f0c3a188436d8dda85e70f7c67c41dd8cca3372071c3dd006219940718dc719ba374c1dd8577013a336c0168ccb0efe1bfc66d84db09a2132426b81dd03ea33f4110c06f00f9038e1ee866519ba18746e940319aea0f7c677400b80161994341867d0062327c6bf40318062002c6be861d1ae900c62c1800b1aea1a0c340818d0c2a360c2d18d670ad5002e33281d900161c2c0718583001615dc17980310132199404e81d9044235bc2078a1f228e1dec8288037075242bc0b08d1f009236c2110c099099219f426b844306cd038e00582f3013219940ec84c90cfa135c071858d0886088430e83679b5e107c5ab85d9169108866d28dc90776107c5a440e3801615dc17980310cca0d3404e81d90d061a0433e867f031a038c6d283bb169e22f445c8b5120a6174c2b5877b0c2a16443078dc70fb241a42d58d551b96195c1b340e3801618740058577013a33545928cca80171994341867d0016327c6d4400b81c60884179809901c6287c1b7809d03b2002c2db83ab167e106420f8dba80170bcc04c80e3143e199400540e385e619945a38ccd01c6002e0058cd919bb1a0c33e8c9e801707641de8b49083e37546b5800b1b91038e1798b47199a02740718d4d1ae23372666c6810cfa35725a3c66503b22d340ec809d07de2d142528b5c964b3ff43f08d4c8e170eec5a642f3968e33545a3870b05e636a41e08b24999700b46b242f383b20bca5a3cb25077a0f7c665470b9a1a1c2c592c66503b22d32385c3bd199904662d2870a800b047c22580050f9501fe08c807e8d4f2d1c59f8637164908862c686a6807700ec11046a783b21a0433e81a5143e191a332c4db09920f3204ec6a7070a02746bc8d5f0b0619946b0838719ea0f946d64d6199de0f946c14d5f9abe358204ec6a7086e0e140ec84db09920f4404e8d5f0b8a36426b0cd7d070e3692353c38503b20bdc26d84c905ea135c0c683550d4e00dc0288d7b086e0f4480d809d004a3584857912d012d35ee0fd8d7d1af302746bbc1d909b613240ea83d082a318ac0a84d7383aa36a2353c0511ae60e141cb8395031a0d540ec82f709b60bd426b80370d4e36826b9c1d903f60e14028803706aa0bdc26d82f509ae06346d283931b6e1a9e857912d0d4d07ee0c6858303f535c67f7814e84ff3fbc13f470b8d0219fc336866f088e09c438585a083f71a0c340835503f535be340867d0c8d35ae1ee8ddc97ab17f45ea4d678cfe27c26b2c3c120a535866b08d79072a36826b0c397073235d2675c3a119d62c5a6afcd5f071e0e546b84d5f9b160e2c6ba4d5d8b1a191a6abcd4f0096)) (q (ReplayFast.packedGroup 6 0x21e1a9835901760dba01bc46303b5008e17989f10b1a158c2ae80231a8e0e0c14687b3006e062c255834307f2251a01bc5630aaa17ac27c840880470bcc4f8858d00460d240438fed006d021e33f81410a56105c19e8169010e1a4c2d1434992d20d5c1a98d2703b9008e4f8896905e619fc01186b10692114c0ee434992d20e9469b402392d2158c2aa802306920f6c2f5402393e21634011803686930bcc1ab83530c8a0772179c9f10cfe163423e835706a616842c88599074a0bcc4b480370b0604fc39483491fb2142c1e9850909ce14d43e88fbb0ae2222c1e7817711990d2639485090aee160c28385030ae215cc45542f38cfe15742aa835506a60e0c2918349051a12ac2de83430b5213e41798f4d1e660e2c7b7434989f616741728ffe80470cf42958169082e168c2818349004516662c885a113e2163435885ad0a72166420a80368b5b19fc20b8fd9027e1fe432082f30dae00da2c8c5a10ac615542c884090bdd16462b185550b2217ba2d4c5630aaa17b41ab83531fb20f4c3fc82f385e6236c2ee89488b471cd42958349100d16862b1855d0452182a1d2c41513e10b1e1638974851b0e9414688608b3b13ec0ed442b86aa0d4c0dbcf371ea20e2c7bb408786ae0d4c1ac8087085606da2ccc6b100361b8a2c6c5630aba163430345918a0a17b22c6c41503f625a42c4c8ab02ee249a2c1c6d5124d15de2bb8789108115de0bf8d388ae7139428981770a6a245c3e88fbb0cc21c244734571922605dc44c4509916205dc49643db9fda0f6a25ac37107cd117e0be888086931cd47e58348882f050420b4453827e141c7ec441987e2114a205c3550a5203bc3e3840a882f19fc4ff43c787e20f1a1edc5630aaa0d5c1a9850707a63ecc2f643a7863619221b7c50308850d262ae85670ce619bc148c33d0f8109c62838156836f1404221418586123f6c384401b8cfa04fc2848fd88027006c00984f700450546287808b87de0f3a011c1b71052061443d401380361384011801306a603240a88e630116104c4408271051b0e9444a8179105d09c673881b71a220d547348d1508fa158c2ae849307ae0f6c1ee83b51cf21eb43088735067a194c0b480d308ce117c1d38918836f21640bd896882a30544440418582fe21ba0a8c08b01422162045c875109205e448b401b80363f640a8808b06a636141aa8d9d027e05042ae855506de06142528343071616f46e6418586a6361409f81410046004c0648d13083e227443a816d109105461a98d85027e05041ac81fb087636f420b889d10ea05c44a9408b80363f6409883531b0a04fc0a083591a26110c20f8875122e05bc44e401b85ea0b9c00284190036022c0a880051a8a0d4c6c383591a2e110c1484151800a35140998d6d049223e2045c26d0266099a00dc4190036103c0458541095d022e20c84b50942012e4b4804990b205fc493401b8832255c1a98d87000a35142bc82e70cfe0bd42ae8567009208f4133801b070a127c005866d0f0205446f6401b92720d546cf83531b0e006c009838b0116373a024c8f9000a35140c283531b0e15e41aa8d9f0cfe158c2ae83490046006c2b382491ada12d41c2849f001619b43bd90211bda183c828859d0c56012423b8d2502120a341388d5b009606dc10686030c22379225ac93906aa367c1a98d87070e36ca20cc3531b0e0d6421d88051b7d10261ab835307990f96288870c8757406429a43a7909605e443b439b8736019c1d2c3a5108205b443743a582e605bc414439b912a21840bc8067105d0b1e368892683f70b1c2ae855503f616f21b3c4fb0cfa0d5c1ac836687230e441f283dd1c550e4677f83df1c590e0e09f84fd03b50d9e0a08382858f0d541a983ab06ce13ec163907b06850d9e163893b068605042b185550ace0d4c84581db09ee13e449a8647126617ac1f885d91a810be6361897a85e717642ed88ce858f0bcc1aa82c705f20e241cb83931e950b1e0f082c685f30d541a982f91e520e6479242f987220e3479842f385f207841a982f306cd0e0e29284de86f30ce43e0436f9a7a1fc21b3c35506a63c9c1c2855d0aaa3d241ca85bd1ea50be61aa8353058e0bcc7938f53072a3d22179c2f31e5e0e2c7b542f3871e0e1c79c42c7870a15742aa85c28523107c12788ec84ff0ce47e0425f83b61b6a0c5c4f90c8106260c4818b0705097627a82dd109d088629c85371fb107ee03485be83bb0fbc4a341db8cfe148c7ec41d58b5241d20d2c30d0bb6139c2f0418782de05e44ce415f96221204587411f8b722b4a089c43d0d2e10fa071c0e30226047c1cc8e8d02be38da08fce8b02be38d2089c38d071e0b1a071c0e302be38ec71c83911c65038e7498e8907223a4204ec4f70a7901fe25a8850807f228404088de806f0a4408940318b96313c2f5402996ba16e4647400b8066451a002c00b006e00a40c38d63006236840058d510b22076401f823d013a134417782f509ae038c6d281fb0b4a16a46c58db108e20a6c03f80051a3e18f468640e38052061c6b180311b42002c6a8809d03b207540d28d0d023e038c6d685ad0b5e16ac6c58d570f9636c2071c02903b2038c00541d5805200c46d0800b1aa2076401f823d013a36bc2b881db03a9061e018818683b716b42d785ab1b16355c1108db083ab36b4071c6131ae5) (ReplayFast.packedGroup 6 0x1b5c14542e78da225c2163c6c309b10b0623782a39f6a416214ec4f90b650a263708ffe85030ccc113424f87e217d200ac015001a093a13bc67909da0ed2136c52503a909861b883ea84bf0ce40b2424f8a4a000c0b3424b8cd2199c08242478cf60f5c1ee83b51036185a0f1c52309f60aec0f182b8843f148c30642119f82083e16f907c8413082436a86cf167508265af86d1166d078e2d58fff0b9603420f0c107034e00020eec3ff0a1a11720eac4f90a81004e009847a839b004c41341bb80261f720ccc0131a15058600987f281ef004c07b40038026000a07fc01301fd02c600980b0817f004c05f412980261c0a091c0130d450466009907681a3004c0684105802615aa012c0130049032e2198129019503ee1ff80e189da1962055c0390525029e053829d0375011e023880880e70d74239405580aa176c2ec8b6e80ab304c2ee8b74808f3ee4237400b829e002a019c60117a9002e16380051a8a002c0198dcf038e02aa019c00b03aa345c0e180051a8a0b9c26482f509ae169c8558de904da093c0198d870886107c60c40338026345c0028d451bd2093c17a82e704da1a0c34084c909ae1604104856b1b7e10fc20d88ea801700cc0058dbf008e014401c813501c100ce0198cdf1b66361c0028d450d06136c264867d077a0b041e6819903ea07742f940339b0e00cc6e783951b6500ce2d38d87001636fc02380051a8a0b9c26482f509ae01440f1912d2156345c1368de908861652005c35d1bda134417782f509ae11f407d8d870016349423a844f0d2a356c1518281186e0e5c1448dce801703ec1ae8ded0016087c6e7400b800a35146c3857b0066011c340867d0b260e5c02a8073208237a468b87e104c23ff4005840f0c9e0b0207dc35d01f616d408c8ded1ab611f426882ef05ea135c69284750546113c1408c3e81f711f41ae8ded000a351426884d701f6373c2ba81050faa1f7c30781191a4a11d485a86951ab50466023803903be052a082c0fb1b9e0e646d940fb8d061a042c084dd202502ae85e8d5a808f35b40028d4505de0bd40b080ab041e373c2ba80471bda164c2dd87e10e620d8468b80fb1ab60a6c13b8c3881f7013c0e6912d0209011e6d980471ab61bb430c8de4808f00146a285750b2e16ec3f087df0e62183c1b080471a2e3494048804d01f604940918d9e820b36cc26884c90a7636fc2988b428157004c0b08d6d000a3514341868105ce132433e82f509ae07840828d5b038a22d410880ab1bda16942b5857f1a5616046f4843b0d4d02ae6ad8d6d0156367c10881191bd9084617782f50ca60a6c8274105820a097a055cd6d05de0bd485280ab1a4a0a746f68279165905866d98d6d000a351426d82ef09920bd41768d5b038a0bdc0f081611b0e0e4c1c38dbf1b3e429405582111a4a0a746f68ddb079609e41dd8b2e82c336cc17682f703c235b40028d451ab6071426d84c9049605846df838d1b3e08441e841618b0235b40028d4505ce0bbc17a90db0862198c0b08265048e349414e8ded04f22c8a17bcd5b1ada00146a282e705de0bd46e7838f07320e546cf8dbf1b0e02ac2188ded053637a4133827704922fd2176c6ed1bca36cc1f18d0083ab070c0028d4505da35b410781c51ab6013c082912d03aa097c6df8d87072636ca176c1c308d60144163cd9f1b660f7c68042c19b0e376c0028d4505ee136c17384c919be082c1e981f91a35097e6ed8db3000a351417b84db05ce13241e88cdf04160efc0fc8b8a83f70bc41718264806f00dc3f28a7102de2b6a0eec5f10b0e0f320edc9c116560acc59c4159933a26e40b78980810f31846318c6b0906285201bc03702e205dc5344037949a05f456a402385fe1bea009c0130aba159c01b813f010e076c0fd84a3070613f43db8cf10cda008c256852506ce0d5c7ec836f1bcd008e01181db006e0e0c4bd4023806e021c4ab81db02b20d0c0fd8013094600dc011835506a625841ed894706b617f422041db92d216242c181db00261054205850f124e25ec38680ed06ad076e00984150816143c01b808707b624fc410854b0812077429a4037924e0bb4163803703b60be41a48880806f15742aa85bd082a097c16080370685076e163892703b607ec00984a30aba159c33684ad06ce0d5c36d8358858f0b1c493434982de0d9c45542c183f6004c251802305810bb64938159058f117c4b44159802612ac0fd4087818a004c2aa856702b20e9c04342c18a46118a146c6e10cbd097e01182ed0b3908861fe804b87561362024c52904fd006e29182c08027004c49c804912d207ec009804b0cfa0d9c146813f0442006a025c2c70aba004c2aa85bd009225a4025803783f60d541a98539006e1b6a025c3f50855006e0fd84fb06ce150414685210e5a12c414540138096004c0fd85390a6e097c1b3801b0735004e1a4854109fa004a231c2b905820cdc67b401383f6004c14643498a4a249c1a4885884bf097c0a0813f0519004e01180d50aaa0d542b384a50a4a0d9c323854109fa0be40098fa71ece0f747c144538a22136220bc47f075510264ab847f12c10e96197870e86df25d447c863712ad0d6601183551f0a3ea41ee8f6885f30be44ba4357920a25ec32d8960869305cc45542f389da0ffc051865883b722040b788aa83173c3c783838b1e15))))) (q (q (q (ReplayFast.packedGroup 6 0xf22173c67906a20d3c276840d10121cac4a242e586620a6e2248676852f1764427425d8bb20972113c4ab10ae11f41a58351044e1e940b9829705360b9443684ef0142108a172c173028e3fb4436429b894a255214bc4a1094a089c4af851902e6255409d8351069e09dc4954227894214743d6847d044e257a140c3370245092e21c8454844f0d441a680d908b9089681882250da61b346644225a06231e43628c7a83c7426c0ed41bf869e0d441da41998c4e1fac3a8419383260aac1578c00832727e41538a16832313ec0da40c7818e406a0c7c52501ee05a20c6c301068d05860f9901a80c708c438b40158b0a1734031401180220052094c0110495048e00881e28027004400941058022058207bc01101ed000e008800281ff004407f40b1802202c205fc011017d0406008812881eb004409140d180220342031c011020900960088024807f05540ab82df098605a2010c32f0ce9007e189869c8033176c0c640119246018c33f85650aae040401f85230f660d1409f87b701ea13f42f6868f0032155c008829d04e2041c1a491168033004400c8021003e0a5c26f856900421e140e0403f80c600fc20a8fed037d00fe031803f082a06fa01fc10100c619fc17385650aae00440c88019003e03d419c85ed082a11cc268803f04560cec21a8199031e17dc0c688a111e20c9415881850d1e253a0c7c33b031e0644113403f85ce15942af860b09621804723803f031b0fdc2739060820321540b98063082a229a07ac361074d018e4bb85fd19160b9c2b28557031a018c07a86db0bda3bd47d083531c1503d603189230426208c3bb832719160b9c0c7818d02023c1477a819301ea071446040f585ce322c49183270426208c3bb80630202064c15282e71916378433e8fed063e3f8418a80f50705064e1a38f2305ea11841ee410180c6248c11281010602235a080c9230426208c3bb832705ce0d1c15280f500ca0d7207ac55f031e15a40c98fed063e0a6414d866d020203d41cd422591821b84031822f0926248c10988230eee0c9c64582e71fda0a041aa83dd10d20ab41a3406399160b9c2af8557045a16fc1c8867d06320d9c11282e500c63f821b3c367045a063c0c68f051dea3e6c0e388bb07e23e021c8c55f0aae16fc0c7818d0db63c1477a8f9b038e2302173c39105cd10d6459888702ee22fa1d3c191031a10d21a4c0110042425425580cc85cb19f40c88193044a08b41a4845302820e9a031c191031a0b94031447389ae11cc46444d78bb624a4268c96b02ee22b2258c88d02ee237a24dc1c51e0111ee78d8ef9038e3ae2239c88902ee234a231c30d0e4a177c24d445f8bb64182229c13f062e3f82221c4e70a921c22044c311011111064078815092e1ddc38a4435862e082a215c5050369107e193879688371a442e041d7821a0b2a01dc1d70b1e00ea207c72d05da10d412b420f82ce0594261820e8213003c0068108830f2ce4532816f15a505660ac840f1496061c566440f82da05cc52e41dd88fe0772205c2ab1a7d0d9e18c8366848b1b2422942138d962e320d2c6cf034907e6183824483ef07e40fb40dd86160372017c213005d004e18980128813081c3fe43eb861e1e0a1f1c30d10190f5e11b80e720fd078e36b81e2869319f4667433991b20f7434c82f485cf0b9c491431f872208b4115892307ae0d241ee831f067205bc28f886510ce13640f3881f0e9e1e321eec3010606219219cc8a707ba019419c43dd8cf60c7c19a806506ba20dc41d83470bfe079c52f43db895641ea1ebc923045a0b7c1ed897709f615942ab83d687b706fc19e888302fa25ba1ebc6d70a463ffc0ea85ee874f22cc431816f110d0e6e1cd835510be05cc412439b8ff621aa1c8c9230daa259436587b312ed094e153823104a50d9e0c8818d06cd0e0e48182a711e90dbe28b856c8503063c0c8828086cf17a4105422585be06440c6820b06de08a411685650abe089418f8361037e0e0c45983670f660d121c1c5d10d82063c0c68383068a2374448886b12520204300884f1c5a389440881c715590e0e2e886c10bd21b5c43e8355112224bc487851d0bfa0fc4293436786ce22ca1b7c229045a15942af82250d820cf419a85d1063e063c1b0887d06de237445988fd125e17fc237851b097a06ac40d8527123a0e447dd83f507e23bec427890d121e0e7c2be892886df0cf419a831f0abe063c1b3836f11c2242430081ab072205f40bc8efb12de216c438834509f641ea1b7c33506060c7c5c688230eee0d1c156890286cf174446184bd0f7622fc45d85e906890d862b285571fda3fc42f5435d90aa0abc481434586ba0d841a284a30a42157c2b48367095a03bc3378475098a1ee21b3c35510f90d8643e834505220d521a2c87d02de0d1445343579eb63d041c38f72868b0d141ae855f0ad212b4339835686bb0d2442a435983ce180484285fa86af15942af8d470f150d1643e834506ae05e442a4357895a0d560b788a6868b21f41aa834512ee25c44ae890307c20ab440d88c11f76213c11685db11ad0d564bb835706aa25741f0890286ab0d541abc6c712e10d564118777064e21f4181834686a707e446b434982f221f219cc83302f2219217cc23108d90bde069845c85eb0bfc18088c485df14442cf427d8cf6079c2ff827c85db) (q (ReplayFast.packedGroup 6 0x5061fa85b91f5502e605a8ab4802b00540df817d124900fe300832d0ed9005600a896710fe02e401f8925028205343e1829a83a70d8c6a183cc817302e40e9872112e502e605c81d2829b215c2458954817302e42738679007e0d441a7852f04760534404840d02761a3c16981c105150536347823b0a6624940bb82d3029a0b74384829111f50b760e0889a852311fc38488ef0522223a169c94b112e24f4148847f128108ee29885330a5e139c2ec82d2817300fc11d80b88283257c23f89548173257c16e82e708fe1b142988141122a244480680b911950b9e243885685bb257c242847f090e0b9c16e8177122a1a3c41f42e78d3a0b7c0e0884710862e3c81b41c18a0e070216ec2dd0d1e20b20e0cce303810b4e1a58351069e0f0c260881105a6178216ec89f08fe226a11dc1d30d1e074c4aa87c30cc20a2c362851109ce19e41a8834f081a08ea145c13b115108ee404870911ed074e11d885682d714a42818210827f079c01040b98bbe05aa01fc03f10fe0a2c0df82e712be08ec05c813f03a620d413ac31702a9074e05c8271027e21143628511011504fe36287c3027e139c1a783510a2219ec09d840d0f9e14d41388274827f1b140aa831306fa223c09f889a81731b14288867b01320cdc176813f05ba074c3d182d902763ee42cf834d01721f0c447434d905a01243028838866f140c05d883f02ee20b417ac52904210bb648a884702ee1f0c44d42e785ea25ca172c2eb2035074e1a8834f09da074c16ec34b06a213b4211429b82ee22a2145c979037e0d4c0bb892484eb0fec4a2424b82a61c9204ac3f70a6900fe43f82750d1e09d4172829b1fda005401f84e1096e12e46828fd1049625b201fc01506960d441a6803f01320254457896d12b203b42118415120e1e8c4be87ab0cb633fa04ac03f01320d2c1a88679012a108c3d187a90f561be405c8099002a0a2c45188f301da18dc4808253123d0a2e1a681dd01a6083c4544095802a254444d80ed082a23fc145895b0cb6025201fc01506a20d3416e895112b2226c49e850d02aa00fc48a831701a61b4c468845d1fee1c9216ec01505ba25b44a1801506960d44330815511e60c5c31b88d50842418c34d42dd85ba22bc0ab815509860b7c7e042dd8a1a0d441a6866102aa0c5c16e87ad08ba034c01f8893111e1b4c09f42dd86960d443d28fbb084218dc47488e5118e1b4c392429b84ea0b9c14d8fed05b90b9e14d80151fda25b214dc6610a3204ec14d824b802a254412588f285cb09d400a85070d1e3f447f6827119c6070417288a312da14544a888f30276092a172c09905ca25cc44986d305cd070683e82df02ca08440e0800285cf0d4444d80e1111d0b96286829b05bb05dc495429b827605dc48a824b11c904fe276813e849719e41a58351069e13b431b824a84eb09d442b42278f7e0cd42818fc1099e031c11340958a1a0d441a68cff012a1bd416c861a82830fdc0a0428b92b21b144ad4275837e08ee0bf8924844f02fc1be41c1899e031a0dfc01512cd02561a8834d012905ae1a5834f09e20b743924015924a00544a284f902d625e4291853d02d625e40df887f082a05bc45441bf82d625e42918015128a13e42a086c10f6625cc23e835104e21a7404c831311ee03844aa868f037e0d4a0b5c22702d624da0dfc17310ad05ae1fa81418a360d341a782e6827f0d2c1a887090c6e419204ac1bf04e9005604a80150d960c9411d401587e2050400a897281ab06343f48628802b03540e08015081e25e200ac979063619f427e813f044e0d2c1a682ed0dae0a0419c816b0e523cb440b801b0b6218bc339801508d107064bc80d50d820fc429187290ba20a2c31a81c109fa0d2c1a8834f09d60f0c3c987a7084211f429f41c1881e25520a0c34b069e0cda06ac09502de21fa04ac1c1115205041728095110a0c9c14d40958dae035439a85ab1a8e172c04a42e59fda070214dc6cb04770d341a783f10a360b9433b41c192e60d2c1a785d90da213c4182872b102213041f883c2828322a40a0817909e604e424981c104761b5c06a87350b5622dc87680948477124c1138351069a0d3c306836706460a6c300885d00221f0c4b190150a2a36641da879b07e20f9a0e0c14109e604e41db841507060c9c14d4141882a0d5204ac0d50b9e158419e90d30cfe1cd4292814109f6095c3e4823b012a119c21481c0853719ec1a8834f05350d9e1a8834f11c619ec193829b8a360a6a1aac6cb12f10ce619d8122844f089c4548355124a0d9c27c826d07b60ce21b3c52506aa24941b383db0a820ce619c82f50db50d9e292827f06aa183449284e109fa13ec1b3838391c625f44a58349860a1b441f8834886cf19ec1a8834f0a3617f4109881b076a04e46d583f110e50d862ec87ba86bb13ec36d4355844e0d4e20a88a8869318043464337860a13c42ec86d1066d0d1631a8420867305e442b433785ba1caa0dcc3f103710cc63d28422863f149427e8540844f2494113816f05eb3fb443f42e784260b962fe8490844f089c4b982f505ca13e484642e5863e19e409d8351069e14741738911126213c417242e7844e04ec291853d212a245427e82e7061e21b218fc2270d82150a17ac2270a8614743608973060a089c09d86db0a461c04173809d06a20d3c49e84f10bb2) (ReplayFast.packedGroup 6 0x158e371884d0fce17c41f88f7c8abb188c5ae433d8a560cf434445578aae05bc2ae456182de2c5a173c08105cd157e2ab816f198a157620a8b168aaf3fb456040bd815e02f401245558e3a308a2a8c26b0d221bba297c65b140d0bc62ef82f10e49119e28f846689af263439242f18e7620420c6c7431011048e5148a17031a28fc1af853f0926048c26b8a47132e27a4109830310461ddc35d9059066a0bc450341b9875e17f40dc42f1855a0bc2091ca3f031a14fc249852f067a048c522453f942e0d7c230c53b1361063650b8a29147e06342308a3f092614be1a489e888c328a42308a19092627743d98a1b0bfe0cbc4e585dd09ae0fc4388446188c217744ea44db8a8a3dfa230c4610f76105452444618f66136a0c6ca29142e14bc342846109e210440c68811098214ec4cf897f00f20f1a29dc16f132d06362978a3f136214ec4ea832509e2104440a87770da2063427e89e9045641f418981e28a770d2450b452f8a5e28a2299ca1908c21eea148c4eb075e0fb4148452f947e285c4ea87bd148a14a63d98a468a13147c0f384678c0a119a281c3f10ad912d628a83af07da12d21f4c3f10a3a0fa227fc9db0cb6279226fc9890cb6264a26ec98b142202944f744db8f76291a26bca170d96291a268ca450da2285a264c4f108210e0e100817f18b9036e1c1820101b605fc0bd8fed1539036e288820101f21b240bf817b02ea31646878af5153a317c2648c2d07c2102c06d865b103a2fe437a80c510a6315a264c4870a22089c62b83f705e614d45fc87cf00263ee41228bc288e3176c1fb9080870732a4100c2010daa0804360838308e21324415847289930f2410044b981b6196c429448384562b4a168c22b14c908060bf82d102ea07ee20a8afc83e708040fd40c783e6120a009c27f0f7e130c26780c70025046618b89a71f6605543df84c90166046439f42d182fe0b42228c2ff032a2d0416d825085a303e425c84510f8a31c424384e507f614d43e883af05a22e241e78fed18f90b467dd8fed19e631f4634872b07fe0b42228c0f90a2213941fd8c6d090e114225cc4b9097705ec55444b98972121c28684e507f6114629a87cf0fa23ee43cc82d98cf60ebc2fe8fe30cee0f9c22882d9076912e607c817b154112de6948c3289630f842378a7889373fe40d2448b832a07f223dc06b16f103e623d852904fe03e223dc47b091626c2248c177142d122e0bb838a88eb11d43698aca89070ccc836447b82fe0e0a23bcc250e4a2dca23acaa70d8a2aa2239c6d5078911c60bd8aa483b7076c15a909888d32b4c0ca8adc8033180400c432986521de2233c0810041104e34f841320a90fa60f3832d075e18041f44295865e19ec14a44618bb217744eb44558bb2177456f44538bfa2b9a21ec301060a2e5a0dac6c319a500f601e81b487bb04641ee40198d9e00620a9c6d102a5074e27f81d2883f1b2c20f44118da210420c7c335031d0bce24182f288730f2453542478a36091a0fbc67903ed00be33d802e886b1b44335442986460c94572442386460c9c1928ae681f30fdc07c442186460c9c5ed44118bb23382207c22d15a5103661a872516f1101e27284e314450bc611689c0858b084c54340a181422fea0e7c5dd0b1504a6180905881f30bc40bb817f13620bc40bf8407081a14b43e38fed018203e40c982c50dba3c4a07cc2f102fe101c7f687c7081a073c29680c10326291407c8a2913aa092c4f440f9a1a603e4294833d01821f1c18b86e3025110363698fed1489101e178817f073705f44cb424b860a092a108c48b0885030629480c1041e084407f42f185e21f1c1c5ca17070705d457e42f1942e0bc40ba8afd082a31ea060c31301810d9e7f68aa485e3285c0bd8c5d0a221a8429684e5154a3fb411282f1103620847dd854b0a6a341c63c8cf30e4a2e12178c51107060e6a15dc5d9174d08467e082eb06ce0842126cf4f1ee20e2c79a4129857604a415c4249849235220f7c2f1012e04620e5c43d0c7e06c20e4c1ef203506d6356824d0369044671781111c1d071e23d84070392072c75641c58002071c0e581c51df9071e78781c71ded101e24d8eea811b153c04643dda03600921e4c6d50d9e31e21e2c6c918f50eae190832317790d3e1a78b1a82b713a42718a9e81e711d423880f302b5082e27484e5156d074612c86b5041504a6333867f0756074440c81288757153c2a9855103a2411a0c9c3ab032630ca1e1c8b705710eae0c98a0705662fd21d3cc0118f218dc63241a9898a06a21bec37d00490b4616882768737167c1c8c60517950e0e1978bb486ff0dfc50582a713f50dfe15782b317ed00ee01d820a86fb046438c4367898e406a074c0f301d10d561758fc086a70b3c10a4351875e10441e1434f961e0d3631b8aec81d303a4012434b808e1c22070c4bb01c10be631b8a3085570aac17c4337848a0fec1d5400d802e003406642fb947a122c65840b9880e02e2176c601210d0b9e300824e85bb31c46948c2e85a712ac380409d894e0272148c35b078906fe19381be816f0c5c05b401585220052102c201040a0bea14dc0970049005600a8476852300541bf428b9f6a11ba11dc4ed0c6e19720fccfbb0cf2338482b84b903f106fe1918be480330c3400c41538bf63f4c0c6414d82a61caa091c3190245))) (q (ReplayFast.packedGroup 6 0x3740fb810a83af1fd417f83470ee2176c0a984a903f1069e34789e68283107c5d1407f834e08a43fa8031034e08a417f81ad00fe0d1c0c287710ee63fc47dd87ef028101fe01882b11fe201fa0d3c1ad0062069c1bc81fd03ae2e7a0fec207006d069e17f82d705aa0d041928adb034e176c0fe87470e92125c40882510bf602641388a5684132b3c012408595b62e6c0b9808483af00c428381ad05fe0d1c3b887570e8a06142ed81d705b607e2103c1531581050603f8ceb0ae62b8c5868a57109e06cc2e88635057e050458141d785fe055c04c825108a22d4c3478209137d06b606a8438831b089c65a410b8cf21cbc1218aab03f9021634789d2809f03546614031809e03540188c0f17fe308c1b087ba8063013c06a8225035a00c4042822904561f9c58f8b5f166e2d2c5b08299060e0f4a042c04f01aa089436f81ad00620214116808d0fce37646eb810b05662e0c62d8bc918ee31d40eb83070e4a079c197818c821703543f3822502162e4c6518c5b087a2f5c21083dd03ce071e0fc87708217035411281c718ea2e845f4810b040e0f720e3c0d5035a1f9c0e38225061213c42af85e1101220543bb83dd17062f2463b827d1861071e11284b9048100c618d81c3009e03540d68299006230846078bff18460c1427883611a6500c60e181ad05320ddc18d804f01aa00c411487e717422e4c5d18b8306120f4a018c1c3045e0c6c02782a3038606b414c80d50dbe071c78f81c7038606b414c80d50dbe00c463f8f22838f070c0e3455f861213c42f08809102a3ee43bb83dd179231dc43c8c8689730c2427885e1101220547dc877707ba2f2463b875915f50a8e0e181ad0532035449082ff07ba1dc47dd84b90e1217646528c9919e60a8a25cc1c3035a0a6406a841f198d0dde18d804f01aa07d43f385f1038606b436f829906ee3bc40ca8c21181e2ffc611909d07a713c469943778386060218dc04f144d081e3b88fbb0ede3ee406a872508de331a0ebcb8303ae316a027c415009d021618d8084809f06b4086804f01aa081c11682990dc610e41658f1f04821764583817318b50d862ec8c2086372d7c2ec8b4a840f06b4086804f01aa1f9c103822b05321b8c21c82cb1e3d0a660de83d3166d090663a81731631082628e81a702e6339c5c141a7834e2b6a103c0d50fce06b4086804f040e1b8c21c82411e3d081e0ef822e83af2f2463a81e708c5013e06a804f011a071e0eb81ac80b7018402d8024811b08b42f8404f81aa0a64114822d040e02340274085841202120dec2b5056e2ffa042cb5f166e2ca45a58b2106460c14159856a809f1b8c21c8b5d010a071c02781bc853303542f8421b89720ddc10d40a7814e0a62151c3270d96157c0bc831b151a0bfc151867681ab31cc1b080d48abf05e4541455d9eba3d0c7ba83c7870e0d0a06acc73078e06b406a83650aaf105437044b98a2e12e2167c605059d147e03281a28a3b2ffc0b98aea8953079c54143d385662ca218dc2b302f22a32185c3df1e1907fe18581fe857f12a43ed40d598e62e7c1b080d4834f065456840d5863620c40d685050aae0afc1e3804904fe097c26783290eba14741158067034e287414485d101aa084c41187770eea0d1a06ac75d188a2d8464882ad07ea16e406a4289862a0a220d3c75d0552069c1e986cb0f690f4e5628c2316c2065428f41a7834e06841e9451f997a324438f83711d5e37d409387408a3b290c5028a370d961fdc0f5432981da28fa15fc557143a155c18d851d106228fc15f80650ee90afe306875d07ba1dbc7dc874b061e079c0b18c450c020ca45b0851f057e1b84791451f8dc218345628c23188a04e430082311bc61d8a28eca3f01da0f1a130c3f504c10f761a39059064e2faa1e3cb17063615ca1c0c22b06f3157460f431b86361a740d683619fda05e4560430f84262faa167c21b0f3a12d20f4c3af0c0a085a0d7c305054e07e469841ad9942048c2af86a1035a08940d78c7503d21cac4048fb9059e2bec28d81b517920de40768c6b07c230c2167c55f0d4206b411281af18ea048c0f485d909e21cda0f4c309061e2ffc3308aa2835f157c0d681e9035e157c35081ad044a048c1678381045a0d8458c8ac30606107c076856687030c9c7d983170cc202dc26384e102aa02b411680eb16322bac56883050bb20ac435540eb841e03ac1ee42cf849e048a0d7c55f035a06bc0f4c2290fce1eea0d7c55f035a048c28f86a1044a093c0f4816f035d07a628f83271f661984270822d059e0c142ec81b50d5607a45d742cf864e2fa45af8c210eb23ed4011424f80ca08ba0d7cac315060c140da41ad98e6157c09181af0359085e33d83ff0892086a0d6cfed042e2b043ba816f0359085e7f68ac10606107a0f5c327151507a61588b20835f019409141ad81da2c5a0b1cfb90425023e30083f1075e1764278867902761474196824f07021e6c3d082cf03d207ac24a8fbb076a15bc3a983c70d3e294c0b18217005a15e4316808f035a06bc00a455f98e6048c2af85630ad2176466145698ad208a4663834917d515d6371833c8ad308a42b4457382de2b022b8cad1055a2bba2b4c22d0dc60cf458b884d0ad115ae27886aa8ad30c94661830509e21aac2ae816f1582198460f45638abe158a2b3cc43055a2d7a2b2c0570049) (q (ReplayFast.packedGroup 6 0xa075c0eb05f50aa64d5847f13590a8e7f283e4853728443898a3483a7074c50d4289888e151414482998a5a12bc6818f92851314bc5234201804208020b1c6d307f6058a100c28902ee080450b4289936208060bf81750a5a075c1008af484fb139c274899883fb283c0fe8a1a84f701742b2427987062892047c081011d095657e8171154909461c18a1281171b3c045424589ce06941fe85488487008457281771795075e00f8cea8043075c0108bca816b089c05a88a502c9090632d8bf483af075c0108c0083af10540eb4219890e285a0ebc02103ae086463d423f98da121462842198a5a1b841e280ed0c1a1f0c2a284b7137506f636481bc8417091c22d420988fe2aea0f0c7cf0fa23ee47dd83e1081a30b20ebc02103ae0782103c65b153107860f08a1683fb272c19781bc83c3036c00f8aa483bb1434075853483af00840bd8a1683a70f844fe41b3834a272a075c48708fe28d2010c0eb00422ec2075c02102fa03ac7f68a8e81d7074c075852d0ae903ae01081b303ae074c010817d0a1e1f0c0758a8f184e304460d872108de13941f78417183103ae075846f10362a3c6088fbb016e11da075c7c30a1e2a4460a8c1d185202dc1f78b77079e12140338c0c816f09d47d980b7015a131c07541d783a60704010817d151d074e010817f13f106f628885ff0bba1cf20d9c6cd184d008601081bd03a619840d941d393d208045ec41bd803e00840d9c17d1509008620a8020835b0e0c1cd4021804211cc7f681bd035a3fb42968511036605f437083650cbe09141058ab7157620841fd854b0a6a11fc0e7c7c3157d06ce7f6852d02fa1b844cb8365070506b60d98699035a06f60be8ac8835b1a6428881bd02fa2adc0d68a72837b0c8c29685050512174425e41b382fa3fb40bf8996835b0fec0e740218a5a08940be80210cc22b2429681a18dbe037e306902e808f2a541568a60804305f40bf80211492266c27383050182031400f8a3d146a28b41fd850d08fe1524395402182fa05fc010851103420c1402380f901be046413a80b3034f229410740df836a263a023cff1132d00860bf817d00421b3436984750cc22922010c17d008e198456480470cc205f453981e702fa011c288866114ea0c8c29687c30dba2afc2378605103e208c07680210e9e1ddc54c8545042a416432d8deb005d011e0be817f008e2764524899b0182031400f8a3d146a28b423f8150808f05f40bf85110342139c02389830182031400f89d1139e273423f8336808f139c288817f0602079c0d380f9008e0314237860510362074410882300423eec37a854b0eee1c9482c8a2514460a9423f83ff0a6a0f7c0ee845b01a609e432980df1401011e0be817f131e011c39241a782fa05fc00f8996834314444cc80c10626031434e8d0514660cdc5154197855a07aa0c6ca7707c2299a0b1c54908210506183832d0215049e67182710d3a02b417080f104110376196862481770174097829a80ff1c2431b80a504a9013e404874b007d010e00081a103c100c60188c728077039c603403786c600ec81b4031806e00c4021804f1fe22a3403f80d502f227dc611822d18420c1420f80ed055102162e886ea80ff1054021404f8086035401b8c21060a06b40188b7100fe08ac594804f0bf62a340e089f7082a06f420f8c2280ff00dc06a8c2116e2010c117841518461e1c1fa80691811013e404841502c6308a021c04f008608b41bc4043809e0e04018803701aa30845758b7102de2a342ed8325060a06b45d7851d04e227dc05d8c1709da17844058042809f00dc018804f16e23fc401b8aeb02de2a32027c03715d60c940d680d518420c142ed81530d562a342768c170d1e14744fb404381020bb201bc037009d00ee1d881071562074a01bc031008608b47f88379008608a401b81ad006200ec19383230f5e2a0c5f5880102f2279a01dc2ff030a00ec0bc808480770d1c3b88fbb01aa105436f807f0366213c31a85d10076107c521403b8076107c65a403b8452183463f8f231c16052473c812702661ccc0b282df05d600ea042c41500fd010e01b81ad0062010c115808505660ca41544085882a0bfc0a085db01ba01fc1388099032e0d1c16a83270eba0214236818c832f1dbc3b88fb90e8a1d5c228821316c1037620a817902a60216193875d01da290a03fc41f1589010e01b815d035a00c411781c300fe0a9c159834101ba176c04281470382060c4f3872719a2079c300860f0e9a1fb410a82190086166c8a240dd80ca274a042c34105660a9c17f8085021604e454b80ed132902165dd80ed13cd01fe17f80dd00fe0c8c82c876f0ee23ee40d3808480ff07044f3807f05aa1ebc236822717b901fe17f83471f6a01fa06ecb9f05fe03741919059034e1dc206eca8302a605e419387af13ce20045f54085882a084c5d1407f882a0c3a01bc1ad00fe08b41158037010a2e7c1598031028e08ac3fa82ff076e176c06e870910221d245f3810b07c6171c09d813d032e060c35c807a81bb0acc3fa82ff01ba042c09d8b0d0d1e26ba085c1e70bb619e40854085806e1fd417f8185068e1dc406e8085034f176c0f381f881bb2b8c5ee8173034d00de3fa867905fe339401b81d70bb603740b78a8303ce042e085823f03ee09ea06ecce50cf22b8c52b81e709ea) (ReplayFast.packedGroup 6 0x26da075c18d14490236046808b082a081a046c08b063603cc03d80f9011a08f407589a9055226844da8b15066d03ae04580f9063605447f680eb144a288c515850d08fe0d2c22140eb811607f417f80f9063605540b1853101d60bb4519416381160c6c07c81fd02aa0c6c11e850f06960824121415593c627944f5847f0a1a058a0a8c08b040203e413a8fb30986083c7e08671066a0422046c08b063603cc03d8cf303fa02344d4899f134226d421181bc811b022c67981fd045e0c6c29682271fda05440aa8221047e05c469d86df011a079c2ef824b05e2375c0fb846284870cdc524423f93b2272c12789c8844328b4507824f1401055618d815513d908667f689b2831b0c6c511818d145505c60b88a488413110c1e789ce82ab0c6c0aa89e083fb0c6c0fe89dc840f0c6c4d84205882a26c20fdc9d913a2272c13389c880f7022c18d807a839f05f450b41a1930a05f44ee417193ae28241288a1882ab03e418d89dd13d6271427f82a30e49054607c831b13ca284c4e88a3b040a06fc50181e70bbe06ba079c2010042268a070cf810a623e4206fc60d205e2f3a045c067011502de35780f2811702dc0b8808a816f02dc0fd817d011502de05b808b02fa314205bc15b045202da01ec501087e00f421d40b781160384045817d01be02da070c17d18f5037e288808b09d22f2c11087c3047d02de0b88d348117068405b808b01be073c289813b02b63fb43308229201a3ecc270831702aa054404c8c5d01c231e464088090f320b9a070c3fb179a2f1433c85d919020a2407041cf816e037c57e415197f22ba46018bfb04861764289813b07f60ebc173879b092a3eec209827681bf022c05b81a102b63fb4114817716122b941a48b1a81172a9404580b782b602dc552841502b608a405b82190532068406f81cf099220240a88814839f056c05b8ab681bf056c05b83f701be073c29686e109ca056c05b850f0452081c29a8209158e2b2454283190a0233a2103c15b016e08a414c80ed040d0d367da8278834306840ad8ff1154906860d0817702b63fc452c41a1876e056c7f880df0d0a14b411485750341031e15e80c682c713c40b1421586460852130c51504c1018e276806285b3111c25b427985fe0b62102c0f904f10016002820486970fdc091434188e6289a11ec4070245080611e820081b7043406d431b821a0e0a176c6c30e0d0afe17f84408343037c342852d0dbe056c11483f70c1a068454241519f721ddc032815100462d8a0d0c6011f01037e06f817d18ba05c40be815b0a5a0afc57f82290aea056c114852d034231f215fc171057d037e55b815b05da2a9c0bb8a5b0452105429686df01be2b2a176cd1d057f1ffc0ad83650a5a155a103c7d70eee1f3c7dc820709620bfc16c8a9a853308a401042458a1a0912144c809102213041a842878c02114a070c0e1088501fe234807f161d056e0ad8b8502b60a6414480270a5a0a1c34282bf0bbe1a3c32583a706810afe0ad829918b90a1e0ad82ed18f1056e0bb828702ee009c0ad828906360bb415f85df05321a3c3258b0f004e14b41a683418be21b8c7d242bf85da0afa194c6ab05ae118a18dc15b053205dc584430f89062b92176cfed05110b76158845085b30c843b542c58bb632aa15fc15b16350a66144869d05c609c40568ce30e321592146cf6f1e620f04702428982b6348a143c15b15b90a0e1ea880303fd0256287809480870654021427d823e2c12133c231054e0a0a122c4850489094618081e0849f0bfc0f0421986460c9c543420795520f8454941e1854e07aa0ebc2071591074e1a58cbe81f731f4638847f01f506b663e80191711063623f844282b7000c127415188de0b12013c02709d2138c27282ed02b6007c01384e909c61394176815b02a20e820adc383131e0314511415182a20314176802709d2139c0ad827d02fe2a9a0adc41502a214b4146415185da009c00f84e309d226440bf815a811705dc3ff407b835a285a013c2ed004e0e0c0a889b105da009c07c823d040214b420a850f07ee1b8403d8013011614d4681865f03c20864128408b87060fdc07c850f0f9e1f447dc87990116094450782d91435022e0be8213133501ee29686e105da03e41c1807b018a0a2451c407b8a5a1b8417680f903a6197c0f082510432022a013c23d05da080429681d704be012420a8acf076e08340a8818d045603dc0138061096610b438f86e10b8a390c7038f551f1a01bc02280830e0a11e403d817b02fa0a1c506418d847a0bb4100852d03ae1054024850f003e1b840e9828d03c20fdc0c6853519f6086450941e182fa05fc4c1899b05f626620e9c5450532074c16e84b709760a220e9c17d02fe137c4cd418d8f9e1f447dc8fbb031a0afc0f0817b03a507860d28c6e831b11ec5c4408b8a1e0fdc29a87d1031a3eec13381e1011631ba176c2ed047a000c010418d8f9e3ee4187817d031a29ba187cb8903c22e0217dc3f70f0d0bb633081510ffd077652489d90936077216dc30d08bd05460b8817502ee0b6c17689cb1316286400f80c501f20544507408b81163162176c6611a410546630815085b705dc0ba8d210d32285a0ccc5fd03310afe0d28aa685770aec5cc4267834a31f2078c267000a031e11980f1017a0514063400384be09fc267805d02c2)))) (q (q (ReplayFast.packedGroup 6 0x2406a84fb151e03ac07dc16f15d903ae60d86a1002212b411483db202a15141208bb10c1a302c2ff842e8013000406a84fb001203ac253857d04ae32a46608ac901f20bfc256822907b609bc69d8c4917de325436082a70c020d1c2a384b481d7000406a84fb00362b2407580f982de2c72075ccc1002208a41ed90150c1a2fbc64a860101a30dc41fa8f4e8037000418c80d506720c6427d86d71ffe096c2f1855b01a243b400d4009801203aa079ca850eb217fc040881f0dee0982075c6cb064e19dc4118777004608b40c3400980020c9c06a84fb002212b411483db001230fc365834d0ced002600090150d42151406a86cb01d600240b184310af903ae350860d064e03ac2fe867706e2207c7b186f70cb612d461d40eb849e30e206fc0df16e503860b78adc81bf000406a80df01c22e9400080d509261b5c19e40e1895a1b2c5ce824f16f5037e56e816f14e5036e0008c8e819b3d6c7a083891f11032e2558542817302e436886c318f502e666486cb18f1022e31b84ed011502560008b9e811b000458b408b931a17e203dc001183d018e15386cb03d5016e27686370f4a3eec13b8427077208ea02ac5db0bb22df2025c0011965009e0008c72804300046614019998a00060b8802102fa05dc0bf81dd004e012c000897f132601244c2828b004205f4000817f03ba05dc4bf8027132604244c387c7131205c413c4001804e05c400081dd004205fc0bb801f003203cc10389a2803301540b880011fe2012c01381dd004205fc00c805b00920bec4e8405b804205dc0bf81dd004e05c400080551fe2012c4d680eb00c626ac02d834307e61e1a031c1710042015402583270e121e54404401980aa05c40008ff1004e0774010817f0032018c03d816b02a901ee0b880010a0e009c0ee802102fe0bd4517406380960774010817f02e21c2431b8809101e3ee424b846f0341006602a817100023fc40ee802102fe05dc0758019134101560b880010a0e3fb401381dd004205fc07c82f51475012e013817100020774010817f02ee05f403d899b136a28f47f6801f04e205ac3e38a4913f6026451a8a0b06fe018a013c17103ba00840bf8177011a26c2010c02102f60152010caa500f6015406d8ff10042022c02584e702e21a7402482fd004e31c42388b80804f05c403d805501b63fc4013808b0096139c102809501722db204ac04b00f6015406d8ff101160084024827f099e09c404c809504be02440b882f30816032c113903703f5032e0b8802703ba012c5bf80cd048a0184626409582e2009c342807b01f62e24122903718a9022e0b881dd00023fc4065817515aa007c574869d05fa054403d87910096139c0d28809101e204c7dc84970a96037c57c83f7012a056c33b848f024207dc16a808a81bf012c0d288130a9605c427384870129032e0b881dd00023fc44d2815100961bf40d94021835a01ec0fe81dd0402012c342852d0dbe037c03d81710002183429686850dbe1a7416f827100420c24273832f0c0a0bbc40d8fbb0bc2174407081070dd6032c0b441ad82e200047f8804b0d0a01ec0d68bce83fb07741c541f7942205d457b415180f62c040ba8a1a811707f41a140878a122612025c209154a3fb4288807b02e214b436f808b00021a7400f815114323fc417e8c03170e0fdc2fe804b186a102c1188c6f00922f343068ddf0749012e0b880010116054413880991fe22e1c00f8c030d3a0bf450c85110a5a1f1c113808718ce14d402587cf0fa22f347dc875704560bbc59d82d503ed04260b8808b02120802104c07b18fa01ec7f68ac8840f01244fa420582e2121c04641fd880a2cc42ac41fb985609145bc41f7856a1df207dc07b02e231a407d8c048087070c02140b582d602d20adc171042105564e8801913c905460a88a188173126c04a407b8172055403d405582e2015205ccfed0171016e81b83b300b502e603d831b02fe05ec0ba80b9154a2bf47f8852b04fe2e1400c8bca817301ec0bf8c7880b7127c05c805a80f705c40ad81dd00f63fc400041dd82e2022a0adc17102b607740bb8204834305c404680010342279413887c70132094c4ed41dd82e2056c50b41d783ae2afa0e7c29f02ad06f633d86791991067e34e8cea82e314b41a08171082a1b5412a40a187fe12d41ad83310f35027e26e809f0141028e16c8c7a813f027c0518a9e831b29a4544819514b905c67f683c880e3039c0384165897e0f9a0b1c5e9020d04261148026811b042404640b58d3a0b7c05a827082ab05ec0bf8aa482a305d40bf8afe8213000434e82e305be09c4223871902ca18f401a80f681f328640bb89b281d7267c0bb89ca811b022c03dc1cf132d0006045831b0922000202ac08b142d000618d808b00f60234114822b004e000420a89a9134a267c4ce89a309ca0bfc2ee819505623fb419489b280030234114802700f6022c07c831b021209fc000850b1fda03ac02a89ef13f61eec4f940eb86360d2c07c80eb063608f41a580f902a205545098a3d0f7a27420aac1dd08fe08242994151939e177414d4109811a08a4013822b00f60c6c04589a9134a26d44cf899d134613942ee82ff064e0ac43558218800308ac114822704be04241a580d3033e00044f789fb138e1ef44f9400183f605440ca800082a326f44e189b9049e) (q (ReplayFast.packedGroup 6 0x17f41098dab089101d620a807481072a140bc89e880ff01fc3d8826080ef011435d849305be0cd403b808317b61a740bc8a86810717f410d817917721a7453c4077866a0b7c249860d0a2a0ffc2238015024627b402d869d0bfa1b2c10984ff08fa261440e813909de1bd410584da808b124c5e54015882a01d420a84930c1a01dc00884ad0a4a005427c81c104da0b4c3c286c1202a15142fe8be107fe03445db8a7d0cb604e42778f7f048e3d8a00ac0f1092600542568bbc802b1054249860d01a60ebc28d85fd07e20cac03b84eb021a057436582130f7a06e440d881f1f761bdc3e184c907ce011400a8217027204f40c180930105005603b849316d22f8c1af84fb15020f6c00a8bd081a717f41f880770926034c3e18bc681a70ebc28d84eb1b56085a03bc49317be149404e407589262fba00ac30309260fe41ad83af04ba13cc1db8147027210543ad80d302f2048c3e1802302861e3c3d182910d3e01dc03a85d10baa175c108867b0cee17f428d881b103e0ed40c486f70802100c1f3837306ea0052108cbf117ca13ec69783ff09020d120a1cfb90f56084c03f8be481e3124c5ec40c7846603c4379403b82860f5c10e803a8153031c05441e99f7a213a07ec54f01f906f615d85dd0589056e53685db157101ee22a8ad70bb62c2a00cc15b004e0acc03d810d03d205e40b98063011a046400f8415012a06f43de8018841f009c104c06302de023205dc12b0175081e1348d18840b3dac7a983c71e71080618286aa800300042aa41fd800231fa06ac00101a907ee0008570824700040914029800200a20fcc0010fcd07de000875c83d300043fb41e180021f4a0eec00115c5074e0008ac2837b000465041b5800230c20d9c001188906be0008cb4835b000455e41a5800231aa0c1c001030506860008a56830b0004583417f80022bba0bec00115f505ee0008a1482ef000448d4175800231d20b8c00118b505ae0008bfe82d300045214165800229020adc001147d05560008ada82a7000459b415180022a8a0a0c001158904ee0008a62821700045e4410980022c6207dc00118ed03e60008ca481e700045d140eb8002048c0bc816d07e22bd2065c0cb154a03860b98a58819705e406540df8da22b1a065c16d15f9029663c817302f2296a050c5150c72207440f86f50dee059422d408b85ca03a203fc51507fe12041b8845c80c70004560405b89f241ea011c01b0013008c3d98023001207d420a85230602018c07d805b02de2c6c368822b013a01fa02dc139060210a40b78ae516361b4402d4063951e2b1c0318a850926296419285db0a460c040fa808b04560b4c04e8a6519ae1714557864b212e06542dc8ee881171b4455b84f1014a1aaa031c5db0da20c8c0f381af03f22a643b884ad02522964018c13b0281008e004802319822afc60d813902de2c442568493187e2f8414a87710d9609e2011c0090602028400884ad092600c427d83db00c6008c6138bef1892022c13c86c104de09b465c82831951022e5f781e7192a04e43b783d90c1a405430083711b31008e09c8493095a022c3658517049e124c25683ab177a1364411877700460194599408b8a2e0eac1808bb117ea079c36585ff09b20e940f5881f04e61262031c30115922a3c0318a988063028424984ad00120c040de8031019604e406f8c2719922fbc6248cb903ce0a9c11883d90115037e00480a1095a032c01880df01721b6c136824f1876311c2a68c3c81bf149425687cd184a2fd460c84d707c2304440e82d30dea107460540cb86022b245478ac715321b1c0f040a180120284065816f15da2c7419386cb04562b4c15887b4819710a40658aed163a2b9428b86cb09b2208c3bb802300ca2b4a065c00902de02865648a8f14b2028454286cb064e1ed4052c2b105a10286365850880ff2b4c158807e80b7042c0a940318db609ba004c00900370004018400980b6006c00480a1014a105466440a58926105436884ad07561b6c624826f054e061465c40a18012006c02d80cb0142002400d805b019603e429180e10da202740b78b0f069e029438482bf0562103a065ca7315922b1c29186d101962964256849315322a1438d809d1575032e2918ac70da20c94563809d15760614158822d14c9022e3aa83ea810b0e541a1405b80362a3c613816f082a2bb200dc00100121a8436586db00b6006c55f8cbb02de2c44249826f17c2074c656401b8002002402d86a10db61b2c045808519860284249826d04de006a050c16f1635021600086a10db60214018851705fe1b2c256849304da093c5de81b51875021600086a10db6158428b82ff010a02840b7822915b902860b78ae4810b1b2c16381b5103605bc7dd8b09109e02140ea408b800229cc5638ac10116124c1368a8506922ada045c08b04522a12045c00114b22b04365820d019603cc1a1405b8002002435086db151e309460f816f15da124c1368bb10692304200dc4ad05fe006c55d8a9901162b1a00dc1390a2e12b400d907b09c202841278bbd187630f423780a507fe016c40d40a18a2e329c6238bed03d232da00dc47d0956006c27a80df177a30ec61c8c3d0c0a029405040df854e08c45f98bdf19120b3c64d401b994e311c5f682cf1925002606f800901d6309c00080d504ae129c00d40eb8002) (ReplayFast.packedGroup 6 0x16014804509f6022409e80670202017405a8005026204b40234005816a00a402284fb01120c643d9806700ba015c116822901a6025c26684d3039209ec0e681051a32039c132833f000902d6014813501b6025c0e4407f8052011427d8089045a019c2e287b30202015c11480b500fe0b0c09a80d3012e13340e4827b046e02ea05ac0670f0a314402e80cf012204c4069821f0e72038c57c828701a1022605a907a80ff017403380450632021401484fb0f0a04f40a1810100fd021635a82931f9210aa03fcc5106321ecc116822902c6021431a81910ba210dc0038c5d00fe02241fc824881132ff45d58c0507f214642b640858b8a02143488c5118ba0fe40ae8f7280ff2be45798ae116020fe41b74047845a171418c81f30aa2074421b8409010a0d0c05b8047023e0222023c16f008e01fa05bcb0902de2ada042c5c5068631740ae8088808b050c01480670202017411680450b8a1b6c2a184a3016a04d4098812d094e033414981110392021418880b6810b192c07980848223131c22b40f380460e9a042cf831f3a02147a340cd89f2075437584cf0dcd025e2638764811706a43c24045808a00a4045908d025a04c43c2822d00ce1714291809d082a040402e805706860574066837d0e7203cc35a83d109aa025c0f782e103a103ce1e6810709aa179c04b8d190c620e9c1ab40cd845a040420a804500ce0d0c0ae80290116423409881350b8a03cc291809d00ba0a4c62e83430112106c06683a707da3dca044c3f9051901fe3af828d077e0eec70040458052022c846812d026204d43c2822d00ce17140798523013a1054080805d0452008c18881f303a202dc0a2871901121e7c06686ef0e720d0c0ce804507da062c1468d0902de011e2dc8a64808b2f641fa80450c02062c1318d090c8e05bc0408111008e01fc55940cd886e106c13540b780ba015c13d81cd040d022e11680670b8a00a40798523013a10540a1800b0202017402b8229098a131c26584f90a720a4c0e4827b01161ce405b81250296039c066831103e606ec35981570686057c0b7818282bf047c684815f1e29060e1fa824d02cb18045424157845a019c2e2822918f2055c1fa824d0c022f2a066c5c50046192c63c83a702ae03340aec5b9030d02de2e28d190046192c63c83a7016e055e625890b15e62f040478b34816f038c08f80cc8117131405b80e900e6131c0d4808b0d7d050e01486c1027a03cc05c413d8052150c253812d026213ec18c85411ffe096c26684cf0bca080c80d827b012e346411c864c81e7150c0968131094603cc2918541098a131c80d827b012e0ba411b8239050a1aa415c402981aa10e4033822d0022171406a8067045a1b8c0148f7707ea0d0a06dc27b0336017402b81cd00ce08b405d81350b8a1314266853d01aa1b8c06d802908721ce47bb8f8d071a3d7a079c52305d607b40f883c3050903c625580d281df1edc00f81228043035401040a181aa10e2026c65b014100ce00d80d5002201dc02681fd0452089436f8033003e03bc078408382d203cc07d8083036503be2fe816902f203ea026c0d500ee089436f804d0c1a04f2029c17503a605e40b2404d809a035436f822500ee08ac13f825f0092130c38f844502ae03ba026c25f04fe014c06a86df044a004403b804d04560e8c036803907ea06da09ec3f51f01004605a801081e317f40a040ef9eca39e4705814906e206b205ac05700ba04b409880f4802310543e18010806707e42f883f51ef9004600880d50dbe089403b80030e7207f43068f811f220e347b2401181de128c03b80b5002a105400884930c1a00cc80a860101e21b2c1fa82130fd63eaa078c4a301a23302077c4150a4a034a05ac4150f8612b400a84930c021834019854501461da47cc40a3896e028c6384077882a314409e8c950d9603bc03b8a2118720abc64681eb059a310203bc0b518a2325436580771fda2abc18180ef191a065c0328b4481df03c40778a2101b601dc27d82f518a205e4557407798a2325436580db0db609b403b413d8d7a036a078c75b01b5034e2a1835d0a7902d606d84ad1871024e00c87b48107176c1868321055e1aaa03bc01500ee146c0418c53189617642814083990600541a48c9280ef31546428349192d00ce03284ad006616e459c8b3316c60fd436582130e26207441185d10dea1ddc13c8b2b00ee190c5aa841d0f862d6203bcb63002a1b6c03b826d169901de109881f0dee180425a83490f862d6a019cc51092600cc2568015168a0c8c64a8c390d9611bc15681ab103e107c3a7835280eb0c1420f40458c020fd41264015892601d45ef80150926011403b80b5010501de022841500ee124c5f780150246024c2498213103e1bdc40e86f50a3617f45f08bd307ea12241b883e7097e0bdc3ad40938a4a425203bc4931796005403a807709260da44f14077892601dc24e8bde80ef124c1b4836b02f229fa03ac015092627a403a8045092601da03ac04500ea105404987c709260d7c0608fed0172034c15782b31751034e69d80d3177e1ed45b340d381a60aac5d987b516c9034e5f887b516d5024e00a849317ca27940df86cb01262a041af8b690f6a0acc3748bac8127124c00a817913c901de0bc8a8480eb105403b83af07e213ac249860d0a2a0ffc02280750cf6))) (q (q (ReplayFast.packedGroup 6 0x3c82053c41500020c7c050cfed0db5027e53985dd02b50156002805518f101be066806e813b0af4119851f00ca0b7c05340958152027c7ab408d800a275203cc0010a4a03c400840638b8a01dc031403f80f200fa042c0490519018e0528f708097148c380402b80563fca013c4f904e2049c099908c80431714052803d019e3d2a00dc3150cfa13e4042809500560f3408386910221000600d802100021984076820e8003009c04e8001024605cc046402180c60084000817c8043018c010809d0142006c002804b000206140aa817f03f61c94157822b1022048c0ee874903fe19840d0404b800a018c010804b09da0274050802101aa000403d81e10401018e00d809d004e05bc0b981230cc2018a027c04f0bc10276013809d0002082204ec01f0035012e025801b018a0004107406f80de3192045c4a30011020e1f48c5c80d701dc5ac40479cbe0524700403980720a4c27b8112808304d409580bb016a031c033805d0196022c0118083002700142e280cf03021ce4023806b002601040d8809d0166061c0ca8c0081672e242fe803d1eb102767718ec9013e3b02041c1350166148c12b808b0196019c06380b50176027407980ab0c9617140678f731e82020c7c440cb826a02cc095809702023464065827a81a31514051855d019f01dc0c3408b826a04ac03380b300e7148408080730115032e0b08074818f02cc09a805d00ce04bc06340c981c61d9a063c4f9211a03062a18701099a13e43b3829d0d2210fc35a40bb816604bc35b40b5816604ac3ad40b381660af400d40b3804e04bc09580570586017433080f5041101de2dc807681530e5c03b40a587ea01da04fc38900ed01b61c38076808707d4021406b80da01aa045c4a30115026e183848a808b0c540224095857a02a2049c3270f6902460a3809e811f04340ed4085857a031a00ac015000100d627e86b7006a1a2a041c39300ed01e639180dc80eb0014117406f891a01da036c0d11d3211647c5406b9d1a3d4c2278f5c80b7017c02c8024802f019403385c500ee015c08080bb02de057a007c00f002e01b2029cafd0d962c72024c3f900ed00f61b880768007176c00140338d820752016c4930001006608384330539004e2a98d52800310540028001006601a411740038646079c0e381288003006406a8415044a0084024825f0066000407d81a500ce05ec00181b5002605440168171159e018407b40038042135c035840b02e2206c0b58fbb003e17ec0a8400184fe133c20a80330042176c18681f501aa089401e80030282014c2f088150eee016c076866103ee00041a3405b81aa105411280210026020a029c4ed09e206bc81b80f88027004c00d4003882a03541128003064e024a01ec0d5082a089401081790bf620247dc8213082a00cc0338168805b13d403c808480330254002c02d00360c4406a8005045a08a400c819f0246014c01e815280a705cc0ee81090692061201ec17702ea042c01e817c8033105401680d5000a08b40378053003201d4047805b004d01d60bd807502d101be016801b000a09d405980c10232069a02dc2b702f20c1420f8140805b00b402d835f045201ba03ec6cb159101be0378601002901be0378601149e05cc53d406f82da05e43008ae0805b00b402d835f082a032a016c0db00b600b426785210a4a3fcc1af800500de014403e406f816a01bc52a407d86be08a403e8091019a2942048c17302da2a8453d80d9073901f60bc808880df05e457a405181d60fc452a8173153900b6114860d01b6016c1af8005045a00b40378f0900a23cd2037c11b022a39840488e8680a300b4114860d01b60d7c002822d014a01dc0288f2b071e171479f405183ca3cfc1c283990e723cec2328167019d00b6114860d00b60d7c002822d00a203240168077072a0e1c0378f1903ca3c32037c11b022a01bc2228e7503ca399a037ce9d03ca3a3a016c05b00a208a4306800500c20d7c84a81f5045a0324037802d2076059c06f406f823a046c78b8e31073e0c2a016ce5d1be23844090802d077a01bc739807d07521bfc04d8e7481933c4408d81151cde3a5c048c091006a111484a80c880a308a430680db06be00141168051020a029403b87390b8a0932082c0d3094201dc16485c50f8e3dc42dc815880a308a4306805b045a029403b8393072a0e1c08281e50e7201447c3846b08ca39d40878e9c820b17147ac40a580c20d7c002822d04520b2408281110a8207540e484fb031e0292082c22d000a0b2c18882c9029e037c1aa873e80ef01dc1a14103873e1ce2080c4c5026d038e35a829c81b7036c06fc05b06be032a06dc525045a1d6c20a866301a5016e1af805b000a036a02dc0050246016c27c83cd0222058c20a86da80b70014091822d01be149402d866302cd037e002853e81b7118450b40d18896113474f40cf82060562052c123014a0222066c173016f05e452c40a5824602940bc80de816b05cc0b68a9c814b048c0ac80a502f205cc15b830514aa0534527408f82a605e409d408995fa05b455240858bb2106414b407f8bfa2fba023cabf18da05bc588404584b22c9c042403d811e05c2014c3910c022f3a002c05700ba019c014804509f60c6400284a7013a025c2be84cd039200f405881ca800b00a402284fb0f0a0404002802300fd) (ReplayFast.packedGroup 6 0x1400084a5006d002e000801309f200140048b85001631e42ed800701b2111c00f8271211a30042128c650032030c21984a501fa0f341bd83b3017e029401e8e8900b242ba009c00500122e140058c790bb6001c008800118ba17c400984f70112031400b822b07d22f2a00bcc01170a04340e78b39011e0b2c0ca8eb4802700140048b85001631e42ed800700220004632842518021ba4044400b80120d9c0b68006801305cc003c01100260074029801b003a005c00880010016001c2538013161e12ac00484f90f0a11f40028b1d15fa2b745888a590cf60c9c2fe86770126022c28b803d07fe029409c84ef10360a940268527076a2bc42e883ad046601141e5401b8026004458d80050022002c00080070956004c00b801d0172002452c84f90f0a006c11587390045006e00280110016000400384ab0026005c00e80b90036296200ec001001213e400385230a821b043d980170022002c00984ab0f0a001452c801d00ea0cec016802300422c4a011c27d014a00840f485db15b10076003822b0002002427c85230a821b043d980110016004c25580051636006e0528add0d0e180457240178016001c00b80088027002c00380090026005e09882708027004c3608001002e00743d9802300020024003801d0f66002c00b808b0956029427c8785000a070c03b80750b8a006c2a2816f03ae3dd2011c00502de29cc5648a650a1208ac542401d802e000400580070956004c360801d00ee05bc000800b000e12ac05284a7000a29cc55d8ac714ca13b4115816505b5007600b80010016001c25580a500261b042538005003a29cc55d8ac709da176c7de8ce0803b05bc00bcaa50002002c00384ab00261b04002801d065a020400b87b318f20d645c240178c020834052860d002d0076000800b000e12ac05280130d8200743d98bcb04562ce463d807703310076000800b0a6e1b6c5e580010016001c255800909f21e14008822b067600b40108c6c8027000400580070956004c00e8023014a002c0008007095608ac2e2800909f21504291878500223ddc067806b00ee03bc7f68027005d008e0008013001213e42a08523004500760098001001213e400385410a46002c255821f003a008e05c8fed02de01f200ec0a51f02180403f40138002002427c80070a82148c00584ab0026087c01480a5002f2f2c0408e3c802708ac59c80010012001c0888005045600ac00584ab0b8a13e42a085230f0a004403b8017014a018c7bb80130bfa02e434a8c711fda008200bc0010016001c255800902220014115802b0b8a088c0528013818e0712003ca170016000400484f9000a005c1928013045602344e0801d132e03bc7f681cf03c627e45228195086a0be424e8006803b05bc00b401393d2004c011801d1489004e0008529000a3fb40098023802e13447f6853a803b005c29d800513aa005c00080ef13f200c40014013802e05bc00e400b8002002c0098008803b021c5394017802226c2005c0170022002c4d840178016285c29d800b8012019c00540138a86012c050400b8002150c025806500ba015c03a80c9159e02c406086da8013048c004803900aa011c03a80010a861b0404b8017002200140b080670082017413d801d0016039c011831d04ae004a005c33302c2019c13d800b0075005e000805d00ae0a3c00b8097004a0b8c80d4047824600e402a800102621adc25180050302001c011818d094e12ac05580110b8a040c0678d2d008e01b470181491cc9015601c80090002048c008800501de08cc15e806700ae016c25384a3025a04c4055851f013a0c5402a85f10b8a033c00a8f6f1e7a01b47ab405b80ae00040028101012e016c13d80bd00e1016e15e82332036058417582e3034604944ef405586661a543b0907e80730194091402d86da0a8435f40098012048c03280408013048c0328008802b00440028014802f02b435b4009824600b4033800100b600240968131094e02ac00086b7000a17c42e28011019e005c04f80850ebe295200bc0050be200446768d090ebe05bc02a4009800a17c403385c500ea015c02e80010022040404b908d02c213f427b8039202a033c1028009039a017c02a8017013d017e04a8f3c80b7019c2e2807500ae0174000801109f61ecc7f6854500b6040404b8161202a09ec01c80d1019e008c2ae80af046a073400b81d6807302ac058803880b7000403384a7015604c400087b30a8a3fb403385c500ae0044067901501a215740eb816f1a1233b2004c001001200142f880f30c9601547ca402f96562d8c1278b32802b015400a807a805b048c00ec0750002128c04b806700ba05840748072802b05bc04f4011882a0044016807500d20292008c01d0022016c365802d0c1a3e0403c80050db6017c7f68caf1b5600443658015000a024416086cb0426146c40f874f140e27540f3813f005e0852048c6bd0001017e00e801100b61b2c016860d1f021b6c0008525000a05e47f68a7301260abc3728a9880b70074016860d00b6001400080b90db609b42f881bd1f41016e0088079148e3fb40bc8ac8803b180400a4011805a01d4034802d00ea029c55284150c1a00a400880010a4a077c0ec805f0eb6420c7e082e9066a016c00e83692076099404881931cb9016e02f805b01fe20f405185450326)) (q (ReplayFast.packedGroup 4 0x14841f4846700663172009c005170a004457e800918da000400986c10dae31e418685db002e127463284ed009d005e000800918da14840028b8500222bf43808082802700145c2801115fa0024636800701ca30cc06b803e8007001c0b980030022014c00c4003802e001c0088005000205cc0bc87b315a62b7452c8b1b04561b4457280030025006e0b98b108033005c0038011000a05cc56e80931639005e0038011002e0064115817315a5006600380170566004400c817315d900660038017055e00440028001003205cc0bc8ae515ba2bc45848a590f7a0d241898b1d05022c6a00cc017000e004400f80cc802f001c008800516722bf45c2822b1796045401f400b80220382004c01100122bf400380b71fda0044002800915ba2bf4003800116361b442ed800b161213c4264817914b2005c569822b085208041598012802f20443a48011000a2b742ed8afd0da2001c00082b704020b5c04d80138dd22bb2005c0110012001456e8b1b0bb62bf4368800700162c3c00b85fb14b2007c57680130566000c57280a50456010c56940178022001456e85db15fa1b44003880f1022125c3a4801714b2007c1388aed01320acc16e8003061d005e0088afd02f2001a005c01115fa001c2128aed003e02da004c0070022002400580888027) (ReplayFast.packedGroup 3 0x400480070022006c63640018006001c0868011000a0004005800f09f213f427b85f1002a01440068f6d022e047474a8e6d00c240ea007c0010a42000c29e400d800e00440378f6c8017000400586d700061484069400b8006150c0004003801601d40e1800280170004250822b001612740068007021a00040078034801b001c008808880170004250849d0456001c009800b000e043400f8271001a44b2009c001094208ac2e28007000601dc15b849d021a00440b9817900260b2c787800f009200d452a401380021ba4003800b82f2002a001c003167208ac5e5801318f600145c281e700222bf4000800918da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25554 : (runProg 6 (evenMask 217) (s25554,get4 s25554 0) p25554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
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
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h56 h60 h68 h72 h80 h88 h96 h103 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u72 (R u68 Z385 68) 72) 88)
  have u70 := (R u88 (R u72 (R u68 Z391 68) 72) 88)
  have u104 := (R u88 (R u72 (R u68 Z398 68) 72) 88)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3857,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 Z1122 88),Z4993,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u45 Z2089 45),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 (R u39 Z2797 39) 56),(R Z6995 u70 70),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4180 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1380,Z5109,Z1380,Z1380⟩,⟨Z2244,Z5756,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7312 u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z557,Z4495,Z557,Z557⟩,⟨(R u29 Z1502 29),(R Z5267 u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z6168 u71 71),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3376,Z7622,Z3376,Z3376⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4905,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1815,(R Z5458 u96 96),Z1815,Z1815⟩,⟨(R u113 Z2551 113),Z6554,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3637,(R Z7814 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3885,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1179 88),(R (R Z5018 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2157,Z5645,Z2157,Z2157⟩,⟨(R u56 Z2857 56),(R Z7089 u71 71),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z472,Z4234,Z472,Z472⟩,⟨Z1411,(R Z5142 u96 96),Z1411,Z1411⟩,⟨Z2273,(R (R Z5808 u60 60) u124 124),Z2273,Z2273⟩,⟨Z3211,Z7390,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z584 16),(R Z4536 u96 96),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1554 29),Z5335,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),Z6270,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3464,Z7728,Z3464,Z3464⟩⟩,⟨⟨Z931,Z4923,Z931,Z931⟩,⟨(R u68 Z1854 68),Z5501,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u49 Z2591 49),(R Z6604 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3688,Z7845,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4080 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1310,Z5049,Z1310,Z1310⟩,⟨Z2186,(R (R Z5699 u60 60) u124 124),Z2186,Z2186⟩,⟨Z2990,(R Z7152 u71 71),Z2990,Z2990⟩⟩,⟨⟨Z502,(R (R Z4302 u60 60) u124 124),Z502,Z502⟩,⟨(R Z1460 u96 96),(R (R Z5184 u60 60) u124 124),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨(R u45 Z2312 45),(R (R Z5861 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3264,Z7525,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4599,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u16 Z1612 16),Z5376,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6382,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3506,Z7756,Z3506,Z3506⟩⟩,⟨⟨Z988,(R (R Z4949 u60 60) u124 124),Z988,Z988⟩,⟨Z1943,(R Z5532 u96 96),Z1943,Z1943⟩,⟨(R Z2677 u120 120),Z6654,(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3733⟩⟩,⟨⟨⟨(R u72 (R u68 Z180 68) 72),Z4124,(R u72 (R u68 Z180 68) 72),(R u72 (R u68 Z180 68) 72)⟩,⟨Z1349,Z5082,Z1349,Z1349⟩,⟨Z2218,(R Z5732 u96 96),Z2218,Z2218⟩,⟨(R Z3022 u60 60),Z7253,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z536,Z4418,Z536,Z536⟩,⟨(R u93 Z1485 93),(R Z5224 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R Z6106 u71 71),Z2329,Z2329⟩,⟨(R (R (R Z3315 u96 96) u120 120) u124 124),(R Z7545 u104 104),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R (R Z3315 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z730 16),(R (R Z4684 u60 60) u124 124),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1736,Z5411,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R Z6502 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3585,Z7789,Z3585,Z3585⟩⟩,⟨⟨(R u88 (R u68 Z1034 68) 88),Z4970,(R u88 (R u68 Z1034 68) 88),(R u88 (R u68 Z1034 68) 88)⟩,⟨(R u39 Z1986 39),(R (R Z5574 u60 60) u124 124),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2768,Z6698,Z2768,Z2768⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3873,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 Z1136 88),Z5000,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z2122 109),Z5612,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2835 u120 120),(R Z7029 u70 70),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4194,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1392,(R Z5116 u96 96),Z1392,Z1392⟩,⟨Z2251,(R (R Z5771 u60 60) u124 124),Z2251,Z2251⟩,⟨Z3180,(R Z7362 u104 104),Z3180,Z3180⟩⟩,⟨⟨Z562,Z4510,Z562,Z562⟩,⟨(R u29 Z1507 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),Z6198,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3386,Z7693,Z3386,Z3386⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4909,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,(R Z5463 u96 96),Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z6570 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3645,Z7820,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4052,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R (R Z5026 u60 60) u124 124),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2165,Z5652,Z2165,Z2165⟩,⟨(R u56 (R Z2866 u24 24) 56),(R Z7093 u71 71),(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z481,(R (R Z4243 u60 60) u124 124),Z481,Z481⟩,⟨Z1415,(R Z5147 u96 96),Z1415,Z1415⟩,⟨Z2283,(R (R Z5815 u60 60) u124 124),Z2283,Z2283⟩,⟨Z3234,Z7495,Z3234,Z3234⟩⟩,⟨⟨Z595,(R Z4546 u96 96),Z595,Z595⟩,⟨(R u29 Z1564 29),Z5347,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),Z6358,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3470,Z7735,Z3470,Z3470⟩⟩,⟨⟨Z936,Z4928,Z936,Z936⟩,⟨(R u68 Z1864 68),Z5509,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u113 Z2605 113),(R Z6612 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3715,Z7851,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4096,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1322,Z5056,Z1322,Z1322⟩,⟨Z2193,(R (R Z5706 u60 60) u124 124),Z2193,Z2193⟩,⟨(R Z2994 u124 124),(R Z7165 u71 71),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z507,(R Z4326 u96 96),Z507,Z507⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z5191 u60 60) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨(R u109 Z2316 109),(R (R Z5872 u60 60) u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u56 Z3272 56),Z7533,(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨(R u16 Z682 16),Z4616,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1659,Z5383,Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z6410,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3531,(R Z7769 u104 104),Z3531,Z3531⟩⟩,⟨⟨Z998,Z4954,Z998,Z998⟩,⟨Z1967,(R Z5537 u96 96),Z1967,Z1967⟩,⟨(R u49 Z2682 49),Z6664,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u72 (R u68 Z186 68) 72),Z4142,(R u72 (R u68 Z186 68) 72),(R u72 (R u68 Z186 68) 72)⟩,⟨Z1356,(R Z5091 u96 96),Z1356,Z1356⟩,⟨Z2229,(R Z5737 u96 96),Z2229,Z2229⟩,⟨Z3042,Z7264,Z3042,Z3042⟩⟩,⟨⟨Z542,Z4435,Z542,Z542⟩,⟨(R u93 Z1489 93),(R Z5236 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R Z6116 u71 71),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4700 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1761,Z5425,Z1761,Z1761⟩,⟨(R u113 Z2519 113),Z6516,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3595,Z7796,Z3595,Z3595⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4976 u60 60) u124 124),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2001 39),Z5579,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2780,Z6708,Z2780,Z2780⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1165,(R Z5005 u96 96),Z1165,Z1165⟩,⟨Z2138,(R (R Z5622 u60 60) u124 124),Z2138,Z2138⟩,⟨(R Z2839 u103 103),(R Z7049 u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4210 u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,Z5126,Z1396,Z1396⟩,⟨(R Z2263 u60 60),Z5782,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3195,(R Z7370 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z568,(R Z4519 u96 96),Z568,Z568⟩,⟨(R u93 Z1531 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2385 45),Z6229,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3422,(R Z7708 u104 104),Z3422,Z3422⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4914,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1826,Z5474,Z1826,Z1826⟩,⟨Z2575,Z6580,Z2575,Z2575⟩,⟨Z3672,Z7829,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4058,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1255 29),(R (R Z5039 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2176,(R Z5658 u96 96),Z2176,Z2176⟩,⟨(R u113 Z2928 113),(R Z7124 u71 71),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z489,Z4248,Z489,Z489⟩,⟨Z1424,Z5156,Z1424,Z1424⟩,⟨(R Z2292 u124 124),Z5842,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3245,(R Z7514 u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u68 Z606 68),(R Z4551 u96 96),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨(R u29 Z1569 29),Z5358,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u16 Z2453 16),Z6367,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3489,(R Z7742 u104 104),Z3489,Z3489⟩⟩,⟨⟨Z944,(R (R Z4934 u60 60) u124 124),Z944,Z944⟩,⟨(R u109 Z1905 109),(R (R Z5518 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2615 113),(R Z6624 u104 104),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4104,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1328,(R Z5062 u96 96),Z1328,Z1328⟩,⟨Z2203,(R (R (R Z5714 u60 60) u96 96) u124 124),Z2203,Z2203⟩,⟨(R Z2998 u124 124),Z7208,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z511,Z4343,Z511,Z511⟩,⟨(R u29 Z1471 29),Z5203,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R Z6050 u70 70),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u56 Z3279 56),Z7537,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z689,Z4655,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5389,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6422,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3542,(R Z7775 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u68 Z1023 68),Z4960,(R u68 Z1023 68),(R u68 Z1023 68)⟩,⟨(R (R Z1974 u70 70) u104 104),Z5545,(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2734,Z6674,Z2734,Z2734⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4154,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2236,(R Z5742 u96 96),Z2236,Z2236⟩,⟨(R Z3048 u124 124),(R Z7271 u104 104),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z546,Z4450,Z546,Z546⟩,⟨(R u93 Z1493 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2337 45),(R Z6134 u71 71),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,Z7560,Z3325,Z3325⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4722 u60 60) u124 124),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u39 Z1770 39),Z5438,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3615,(R Z7804 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u93 Z1077 93),Z4981,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u56 (R u39 Z2033 39) 56),Z5586,(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨(R Z2784 u120 120),(R Z6913 u70 70),(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1172 u24 24),(R Z5010 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2151,(R (R Z5635 u60 60) u124 124),Z2151,Z2151⟩,⟨(R u56 Z2846 56),(R Z7085 u71 71),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z459,Z4220,Z459,Z459⟩,⟨Z1407,(R (R Z5135 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2267 u60 60),Z5797,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3205,Z7377,Z3205,Z3205⟩⟩,⟨⟨Z575,(R Z4532 u96 96),Z575,Z575⟩,⟨(R u93 Z1535 93),Z5305,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z6238,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3432,Z7719,Z3432,Z3432⟩⟩,⟨⟨Z906,Z4919,Z906,Z906⟩,⟨Z1835,Z5480,Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6587,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3680,Z7838,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4067,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u93 Z1299 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2182,(R (R Z5669 u60 60) u124 124),Z2182,Z2182⟩,⟨(R Z2967 u60 60),(R (R Z7145 u71 71) u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z497,Z4277,Z497,Z497⟩,⟨(R Z1437 u60 60),Z5163,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u45 Z2301 45),(R (R Z5851 u60 60) u124 124),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,Z7521,Z3258,Z3258⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4580 u60 60) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1593 93),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R Z6371 u104 104),Z2473,Z2473⟩,⟨Z3500,Z7748,Z3500,Z3500⟩⟩,⟨⟨Z979,(R Z4941 u96 96),Z979,Z979⟩,⟨Z1930,Z5523,Z1930,Z1930⟩,⟨(R u56 Z2647 56),Z6636,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3727⟩⟩,⟨⟨⟨(R u72 (R u68 Z173 68) 72),(R (R Z4112 u60 60) u124 124),(R u72 (R u68 Z173 68) 72),(R u72 (R u68 Z173 68) 72)⟩,⟨Z1345,(R (R Z5070 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2209,(R Z5719 u96 96),Z2209,Z2209⟩,⟨Z3015,(R Z7240 u104 104),Z3015,Z3015⟩⟩,⟨⟨Z519,Z4362,Z519,Z519⟩,⟨(R u29 Z1475 29),Z5216,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2324 109),(R Z6084 u70 70),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7541 u104 104),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4667,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5405 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6432,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3566,Z7783,Z3566,Z3566⟩⟩,⟨⟨(R u88 (R u68 Z1027 68) 88),Z4965,(R u88 (R u68 Z1027 68) 88),(R u88 (R u68 Z1027 68) 88)⟩,⟨(R u39 Z1981 39),(R (R Z5556 u60 60) u124 124),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R u56 Z2748 56),Z6687,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3765⟩⟩,⟨⟨⟨Z267,Z4170,Z267,Z267⟩,⟨Z1370,Z5103,Z1370,Z1370⟩,⟨Z2240,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7289,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z551,(R (R Z4460 u60 60) u124 124),Z551,Z551⟩,⟨(R u93 Z1498 93),(R Z5262 u96 96),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2357 109),(R Z6148 u71 71),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,Z7587,Z3339,Z3339⟩⟩,⟨⟨(R u16 Z789 16),(R (R Z4727 u60 60) u124 124),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1799,(R Z5443 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6544,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3620,(R Z7809 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z1114,(R (R Z4988 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u56 Z2042 56),(R Z5599 u96 96),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u56 Z2789 56),(R Z6952 u70 70),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1125 88),Z4996,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u45 Z2090 45),(R Z5606 u96 96),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u39 Z2803 39),(R Z7003 u70 70),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨(R Z321 u8 8),Z4186,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1383,Z5110,Z1383,Z1383⟩,⟨Z2246,(R (R Z5758 u60 60) u124 124),Z2246,Z2246⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7314,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z559,(R (R Z4502 u60 60) u124 124),Z559,Z559⟩,⟨(R u29 Z1503 29),Z5272,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6178,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3382,Z7625,Z3382,Z3382⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4906,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1817 u103 103),(R Z5459 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2552 113),Z6556,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3639,(R Z7816 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3886,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1181 88),Z5022,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2158,Z5646,Z2158,Z2158⟩,⟨(R u56 (R Z2862 u24 24) 56),(R Z7090 u71 71),(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z475,Z4235,Z475,Z475⟩,⟨Z1412,(R Z5143 u96 96),Z1412,Z1412⟩,⟨Z2275,Z5809,Z2275,Z2275⟩,⟨Z3216,Z7492,Z3216,Z3216⟩⟩,⟨⟨(R Z589 u4 4),(R (R (R Z4542 u60 60) u96 96) u124 124),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u29 Z1555 29),Z5340,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2411 109),Z6278,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3465,Z7729,Z3465,Z3465⟩⟩,⟨⟨Z932,Z4924,Z932,Z932⟩,⟨Z1858,Z5502,Z1858,Z1858⟩,⟨(R u113 Z2602 113),(R Z6606 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3707,Z7846,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1311,Z5050,Z1311,Z1311⟩,⟨Z2187,Z5700,Z2187,Z2187⟩,⟨Z2991,(R Z7157 u71 71),Z2991,Z2991⟩⟩,⟨⟨Z503,Z4310,Z503,Z503⟩,⟨(R (R Z1461 u96 96) u124 124),Z5185,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z5866 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u56 Z3266 56),Z7527,(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4603,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u16 Z1618 16),Z5377,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6394,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3527,Z7757,Z3527,Z3527⟩⟩,⟨⟨Z989,Z4951,Z989,Z989⟩,⟨Z1945,(R Z5533 u96 96),Z1945,Z1945⟩,⟨(R Z2678 u124 124),Z6656,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z182 68),Z4126,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1353,Z5083,Z1353,Z1353⟩,⟨Z2223,(R Z5733 u96 96),Z2223,Z2223⟩,⟨(R Z3023 u60 60),Z7256,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z537,Z4419,Z537,Z537⟩,⟨(R u93 Z1486 93),Z5230,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R Z6113 u71 71),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u124 124),Z7546,(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R (R Z3316 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z750,Z4691,Z750,Z750⟩,⟨Z1749,(R (R Z5416 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u113 Z2516 113),(R Z6504 u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3589,Z7792,Z3589,Z3589⟩⟩,⟨⟨(R u68 Z1035 68),Z4972,(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u39 Z1987 39),Z5575,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2769,Z6699,Z2769,Z2769⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1146 u70 70),Z5001,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨(R u109 Z2128 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7033 u70 70),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4196,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1393,Z5117,Z1393,Z1393⟩,⟨Z2255,Z5774,Z2255,Z2255⟩,⟨Z3181,Z7363,Z3181,Z3181⟩⟩,⟨⟨Z563,(R Z4513 u96 96),Z563,Z563⟩,⟨(R u29 Z1508 29),Z5283,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R Z6202 u104 104),Z2382,Z2382⟩,⟨Z3413,(R Z7697 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4910 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,Z5464,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z6572 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3647,Z7821,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4054,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5027,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2166,(R Z5653 u96 96),Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R (R Z7099 u71 71) u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z483,(R (R Z4244 u60 60) u124 124),Z483,Z483⟩,⟨Z1416,Z5148,Z1416,Z1416⟩,⟨Z2286,Z5816,Z2286,Z2286⟩,⟨Z3235,Z7497,Z3235,Z3235⟩⟩,⟨⟨(R u68 Z599 68),(R Z4547 u96 96),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u29 Z1566 29),(R (R Z5349 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),Z6362,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3471,Z7737,Z3471,Z3471⟩⟩,⟨⟨Z941,Z4930,Z941,Z941⟩,⟨(R Z1865 u104 104),(R Z5510 u96 96),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2612 113),(R Z6613 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4100,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1323,Z5057,Z1323,Z1323⟩,⟨Z2197,(R Z5708 u96 96),Z2197,Z2197⟩,⟨(R Z2995 u124 124),Z7202,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z508,(R Z4327 u96 96),Z508,Z508⟩,⟨(R (R Z1465 u96 96) u124 124),Z5192,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6032 u70 70) u71 71),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u56 Z3273 56),Z7534,(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨(R u16 Z685 16),Z4619,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5385,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2496 49),Z6414,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3536,(R Z7770 u104 104),Z3536,Z3536⟩⟩,⟨⟨Z1004,(R Z4955 u96 96),Z1004,Z1004⟩,⟨(R Z1971 u104 104),(R (R (R Z5539 u60 60) u96 96) u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2708 113),Z6668,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z187 68),(R Z4146 u96 96),(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1357,Z5092,Z1357,Z1357⟩,⟨Z2232,(R Z5738 u96 96),Z2232,Z2232⟩,⟨Z3044,(R Z7266 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z543,Z4442,Z543,Z543⟩,⟨(R u93 Z1490 93),Z5242,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z6126 u71 71),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,Z7556,Z3320,Z3320⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4702,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨Z1762,Z5429,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z6518,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3596,(R Z7797 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u29 Z1057 29),Z4977,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u39 Z2002 39),Z5580,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2781 u120 120),Z6709,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1167,(R Z5006 u96 96),Z1167,Z1167⟩,⟨Z2144,Z5623,Z2144,Z2144⟩,⟨(R u56 Z2841 56),(R Z7054 u71 71),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4211 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1400,(R Z5127 u96 96),Z1400,Z1400⟩,⟨Z2264,(R (R Z5786 u60 60) u124 124),Z2264,Z2264⟩,⟨Z3198,(R Z7371 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z569,(R Z4520 u96 96),Z569,Z569⟩,⟨(R u93 Z1532 93),Z5301,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2386 45),Z6230,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3424,(R Z7711 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4915,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1829,Z5476,Z1829,Z1829⟩,⟨(R u49 Z2577 49),Z6582,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3674,Z7832,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4062,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1281 93),Z5040,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2177,(R (R (R Z5660 u60 60) u96 96) u124 124),Z2177,Z2177⟩,⟨(R u113 Z2933 113),(R (R Z7137 u71 71) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z491,(R Z4270 u96 96),Z491,Z491⟩,⟨Z1425,Z5158,Z1425,Z1425⟩,⟨(R Z2293 u124 124),(R (R Z5844 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3246,Z7516,Z3246,Z3246⟩⟩,⟨⟨Z607,Z4556,Z607,Z607⟩,⟨(R u93 Z1590 93),(R (R Z5360 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u16 Z2454 16),Z6368,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3491,(R Z7743 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z959,Z4935,Z959,Z959⟩,⟨(R u109 Z1906 109),Z5520,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2616 113),(R Z6628 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4109 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1330,Z5063,Z1330,Z1330⟩,⟨Z2204,(R Z5715 u96 96),Z2204,Z2204⟩,⟨Z2999,Z7209,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R u29 Z1472 29),(R (R Z5205 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2321 109),(R (R Z6070 u70 70) u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3280,Z7538,Z3280,Z3280⟩⟩,⟨⟨Z696,Z4656,Z696,Z696⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5398,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3543,Z7776,Z3543,Z3543⟩⟩,⟨⟨Z1024,Z4961,Z1024,Z1024⟩,⟨(R Z1975 u70 70),(R (R Z5548 u60 60) u124 124),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u56 Z2736 56),Z6676,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3762⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z4155,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨Z1362,(R (R Z5099 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2237,(R (R (R Z5744 u60 60) u96 96) u124 124),Z2237,Z2237⟩,⟨(R Z3049 u124 124),Z7274,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z547,Z4451,Z547,Z547⟩,⟨(R u93 Z1494 93),(R Z5258 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2338 45),(R (R Z6138 u71 71) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,Z7562,Z3328,Z3328⟩⟩,⟨⟨(R u16 Z783 16),(R (R Z4723 u60 60) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u39 Z1771 39),(R (R Z5440 u60 60) u124 124),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u49 Z2525 49),(R Z6538 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3617,(R Z7805 u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u93 Z1082 93),Z4982,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z2035 39),Z5593,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2785,(R Z6946 u70 70),Z2785,Z2785⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1173 u24 24),(R Z5011 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2152,(R (R Z5640 u60 60) u124 124),Z2152,Z2152⟩,⟨(R u56 Z2851 56),(R Z7086 u71 71),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z460,Z4227,Z460,Z460⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨(R Z2268 u60 60),(R (R Z5799 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3207,Z7383,Z3207,Z3207⟩⟩,⟨⟨(R u16 Z577 16),(R Z4533 u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1536 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6242,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3451,Z7722,Z3451,Z3451⟩⟩,⟨⟨Z907,Z4920,Z907,Z907⟩,⟨(R u68 Z1848 68),Z5489,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u49 Z2588 49),Z6588,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3682,Z7839,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4074,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1304,Z5045,Z1304,Z1304⟩,⟨Z2183,(R (R Z5677 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z2970 u60 60),(R (R Z7146 u71 71) u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z498,Z4278,Z498,Z498⟩,⟨(R Z1438 u60 60),(R (R Z5175 u60 60) u124 124),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u45 Z2302 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3260,Z7522,Z3260,Z3260⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4584,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1594 93),(R Z5371 u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2482 u104 104),(R Z6372 u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3501,Z7750,Z3501,Z3501⟩⟩,⟨⟨Z983,Z4942,Z983,Z983⟩,⟨Z1936,Z5527,Z1936,Z1936⟩,⟨(R Z2652 u60 60),Z6644,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3729⟩⟩,⟨⟨⟨(R u72 (R u68 Z174 68) 72),Z4118,(R u72 (R u68 Z174 68) 72),(R u72 (R u68 Z174 68) 72)⟩,⟨Z1346,Z5071,Z1346,Z1346⟩,⟨Z2210,(R Z5720 u96 96),Z2210,Z2210⟩,⟨Z3018,Z7242,Z3018,Z3018⟩⟩,⟨⟨Z522,Z4364,Z522,Z522⟩,⟨(R u29 Z1477 29),Z5217,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),(R Z6088 u70 70),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7542 u104 104),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4671,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨Z1723,Z5406,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z6448,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3570,Z7784,Z3570,Z3570⟩⟩,⟨⟨(R u68 Z1029 68),Z4967,(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R u39 Z1982 39),Z5558,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u56 Z2749 56),Z6688,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3767⟩⟩,⟨⟨⟨(R Z269 u8 8),Z4172,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1374,(R Z5104 u96 96),Z1374,Z1374⟩,⟨Z2241,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2241,Z2241⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7291,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z554,Z4467,Z554,Z554⟩,⟨(R u93 Z1499 93),(R Z5263 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2358 109),(R Z6150 u71 71),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3372,Z7601,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4728 u60 60) u124 124),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1812 u103 103),(R (R Z5451 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3632,(R Z7810 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R Z1116 u24 24),Z4990,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u56 Z2044 56),(R Z5601 u96 96),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u56 (R u39 Z2790 39) 56),(R Z6953 u70 70),(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1132 88),Z4997,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u109 Z2110 109),(R Z5607 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u39 Z2807 39),(R (R Z7010 u70 70) u104 104),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z406,Z4187,Z406,Z406⟩,⟨Z1389,(R (R Z5112 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2247,Z5760,Z2247,Z2247⟩,⟨Z3158,Z7316,Z3158,Z3158⟩⟩,⟨⟨Z560,(R (R Z4504 u60 60) u124 124),Z560,Z560⟩,⟨(R u29 Z1504 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),Z6182,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3384,Z7629,Z3384,Z3384⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4907,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R (R Z5461 u60 60) u96 96) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6566,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3642,(R Z7817 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4050,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1183 88),Z5023,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2159,(R (R Z5650 u60 60) u124 124),Z2159,Z2159⟩,⟨(R u56 (R Z2864 u24 24) 56),(R Z7091 u71 71),(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z478,Z4236,Z478,Z478⟩,⟨Z1413,(R (R (R Z5145 u60 60) u96 96) u124 124),Z1413,Z1413⟩,⟨Z2279,Z5810,Z2279,Z2279⟩,⟨Z3232,(R Z7493 u104 104),Z3232,Z3232⟩⟩,⟨⟨(R u68 Z593 68),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 Z1556 29),Z5342,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),Z6292,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3467,(R Z7733 u104 104),Z3467,Z3467⟩⟩,⟨⟨Z933,(R Z4926 u96 96),Z933,Z933⟩,⟨(R u68 Z1859 68),(R (R Z5507 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u113 Z2603 113),(R Z6608 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3708,Z7847,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4087,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1316,(R (R Z5054 u60 60) u124 124),Z1316,Z1316⟩,⟨Z2188,Z5701,Z2188,Z2188⟩,⟨Z2992,(R Z7158 u71 71),Z2992,Z2992⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨(R (R Z1462 u96 96) u124 124),Z5186,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z5867 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3267,(R Z7531 u104 104),Z3267,Z3267⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4611 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u16 Z1625 16),(R (R Z5379 u60 60) u124 124),(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6400,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3528,Z7761,Z3528,Z3528⟩⟩,⟨⟨Z991,Z4952,Z991,Z991⟩,⟨Z1946,(R Z5535 u96 96),Z1946,Z1946⟩,⟨(R (R Z2679 u120 120) u124 124),Z6658,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u72 (R u68 Z184 68) 72),Z4130,(R u72 (R u68 Z184 68) 72),(R u72 (R u68 Z184 68) 72)⟩,⟨Z1354,(R (R Z5085 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2224,(R (R (R Z5735 u60 60) u96 96) u124 124),Z2224,Z2224⟩,⟨(R Z3024 u60 60),Z7259,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z539,(R Z4427 u96 96),Z539,Z539⟩,⟨(R u93 Z1487 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R Z6114 u71 71),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3317,Z7548,Z3317,Z3317⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),(R (R Z4698 u60 60) u124 124),(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨Z1759,Z5418,Z1759,Z1759⟩,⟨(R u113 Z2517 113),Z6506,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3591,Z7793,Z3591,Z3591⟩⟩,⟨⟨Z1042,Z4973,Z1042,Z1042⟩,⟨(R u39 Z1996 39),Z5576,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2778,Z6700,Z2778,Z2778⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1148,(R Z5002 u96 96),Z1148,Z1148⟩,⟨Z2133,Z5616,Z2133,Z2133⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7039 u71 71),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4198,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1394,Z5122,Z1394,Z1394⟩,⟨Z2257,(R (R Z5776 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3182,Z7364,Z3182,Z3182⟩⟩,⟨⟨Z565,(R Z4514 u96 96),Z565,Z565⟩,⟨(R u29 Z1509 29),Z5293,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z6204 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3417,Z7701,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4911,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1823,(R (R Z5470 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2557 113),Z6574,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3649,Z7822,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4055,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5028,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2174,(R Z5654 u96 96),Z2174,Z2174⟩,⟨(R u49 Z2901 49),(R Z7103 u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z486,Z4246,Z486,Z486⟩,⟨Z1418,Z5152,Z1418,Z1418⟩,⟨Z2290,(R (R Z5840 u60 60) u124 124),Z2290,Z2290⟩,⟨Z3237,Z7500,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z600 68),(R Z4548 u96 96),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨(R u29 Z1567 29),Z5353,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z6365,Z2435,Z2435⟩,⟨Z3472,Z7740,Z3472,Z3472⟩⟩,⟨⟨Z942,Z4931,Z942,Z942⟩,⟨Z1871,Z5515,Z1871,Z1871⟩,⟨(R u113 Z2613 113),(R Z6616 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4102,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1326,Z5058,Z1326,Z1326⟩,⟨Z2198,(R Z5710 u96 96),Z2198,Z2198⟩,⟨(R Z2996 u124 124),Z7206,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z509,(R Z4328 u96 96),Z509,Z509⟩,⟨(R u29 Z1469 29),(R Z5197 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2318 109),(R Z6036 u70 70),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3274,Z7535,Z3274,Z3274⟩⟩,⟨⟨(R u16 Z686 16),Z4620,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5387 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),(R Z6418 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3538,(R Z7771 u104 104),Z3538,Z3538⟩⟩,⟨⟨(R u88 (R u68 Z1021 68) 88),Z4957,(R u88 (R u68 Z1021 68) 88),(R u88 (R u68 Z1021 68) 88)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5540 u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u113 Z2713 113),Z6670,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z191 68),(R Z4147 u96 96),(R u68 Z191 68),(R u68 Z191 68)⟩,⟨Z1358,Z5093,Z1358,Z1358⟩,⟨Z2233,(R (R (R Z5740 u60 60) u96 96) u124 124),Z2233,Z2233⟩,⟨(R Z3046 u124 124),(R Z7267 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z544,Z4444,Z544,Z544⟩,⟨(R u93 Z1491 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2335 45),(R Z6130 u71 71),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z7558,Z3323,Z3323⟩⟩,⟨⟨(R u16 Z778 16),Z4703,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1763,(R Z5432 u96 96),Z1763,Z1763⟩,⟨Z2522,Z6532,Z2522,Z2522⟩,⟨Z3613,(R Z7798 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u93 Z1070 93),Z4978,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u39 Z2031 39),(R (R Z5584 u60 60) u124 124),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2782 u120 120),Z6712,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3879,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1170 u24 24),(R Z5007 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2145,Z5624,Z2145,Z2145⟩,⟨(R u56 Z2843 56),(R Z7082 u71 71),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4212 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,Z5132,Z1401,Z1401⟩,⟨(R Z2265 u60 60),(R (R Z5787 u60 60) u124 124),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3199,(R Z7372 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z571 16),(R Z4527 u96 96),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R u93 Z1533 93),Z5302,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6231,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3427,Z7712,Z3427,Z3427⟩⟩,⟨⟨Z894,Z4916,Z894,Z894⟩,⟨Z1830,(R (R Z5478 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z6584,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3675,Z7834,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4063,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u93 Z1286 93),Z5041,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2178,(R Z5661 u96 96),Z2178,Z2178⟩,⟨Z2946,(R Z7138 u71 71),Z2946,Z2946⟩⟩,⟨⟨Z492,Z4274,Z492,Z492⟩,⟨Z1427,Z5160,Z1427,Z1427⟩,⟨(R Z2294 u124 124),Z5846,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3254,Z7517,Z3254,Z3254⟩⟩,⟨⟨(R u68 Z611 68),Z4564,(R u68 Z611 68),(R u68 Z611 68)⟩,⟨(R u93 Z1591 93),(R Z5363 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2456,(R Z6369 u104 104),Z2456,Z2456⟩,⟨Z3495,(R Z7744 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z960,Z4936,Z960,Z960⟩,⟨(R Z1920 u103 103),(R Z5521 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2617 113),Z6630,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4110 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1333,Z5064,Z1333,Z1333⟩,⟨Z2206,(R Z5716 u96 96),Z2206,Z2206⟩,⟨Z3011,Z7210,Z3011,Z3011⟩⟩,⟨⟨Z516,Z4351,Z516,Z516⟩,⟨(R u29 Z1473 29),(R Z5211 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),(R (R Z6072 u70 70) u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u56 Z3284 56),(R Z7539 u104 104),(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),(R (R Z4663 u60 60) u124 124),(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5400 u60 60) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3563,Z7781,Z3563,Z3563⟩⟩,⟨⟨(R u68 Z1025 68),(R (R Z4963 u60 60) u124 124),(R u68 Z1025 68),(R u68 Z1025 68)⟩,⟨(R (R Z1976 u70 70) u104 104),Z5550,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u56 Z2737 56),Z6680,(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3763⟩⟩,⟨⟨⟨Z256,Z4164,Z256,Z256⟩,⟨Z1368,Z5100,Z1368,Z1368⟩,⟨Z2238,(R Z5745 u96 96),Z2238,Z2238⟩,⟨(R Z3050 u124 124),Z7279,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z548,(R (R Z4458 u60 60) u124 124),Z548,Z548⟩,⟨(R u93 Z1495 93),(R Z5259 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z6140 u71 71) u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3333,Z7563,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4724 u60 60) u124 124),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u39 Z1772 39),Z5441,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u49 Z2526 49),(R Z6540 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3618,(R Z7806 u104 104),Z3618,Z3618⟩⟩,⟨⟨Z1095,Z4985,Z1095,Z1095⟩,⟨(R u56 (R u39 Z2036 39) 56),(R (R Z5595 u60 60) u124 124),(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R Z2786 u120 120),(R Z6950 u70 70),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3883,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1175 88),Z5014,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2154,Z5642,Z2154,Z2154⟩,⟨(R u56 Z2852 56),(R (R Z7087 u71 71) u104 104),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z463,Z4228,Z463,Z463⟩,⟨Z1409,(R Z5139 u96 96),Z1409,Z1409⟩,⟨Z2269,Z5800,Z2269,Z2269⟩,⟨Z3208,Z7384,Z3208,Z3208⟩⟩,⟨⟨(R u16 Z578 16),(R Z4534 u96 96),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R Z1552 u96 96),(R (R Z5311 u60 60) u124 124),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6258,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3455,Z7725,Z3455,Z3455⟩⟩,⟨⟨Z927,Z4921,Z927,Z927⟩,⟨Z1852,(R (R Z5496 u60 60) u124 124),Z1852,Z1852⟩,⟨(R u49 Z2589 49),Z6598,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3684,Z7841,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4078 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1307,Z5046,Z1307,Z1307⟩,⟨Z2184,(R (R Z5690 u60 60) u124 124),Z2184,Z2184⟩,⟨Z2979,(R (R Z7148 u71 71) u104 104),Z2979,Z2979⟩⟩,⟨⟨Z499,Z4280,Z499,Z499⟩,⟨Z1442,Z5178,Z1442,Z1442⟩,⟨(R u45 Z2305 45),Z5856,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3261,(R Z7523 u104 104),Z3261,Z3261⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4595,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1595 93),Z5373,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6374,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3503,Z7754,Z3503,Z3503⟩⟩,⟨⟨Z985,Z4946,Z985,Z985⟩,⟨Z1937,(R (R Z5529 u60 60) u124 124),Z1937,Z1937⟩,⟨(R (R Z2675 u120 120) u124 124),Z6650,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3730⟩⟩,⟨⟨⟨(R u72 (R u68 Z178 68) 72),Z4119,(R u72 (R u68 Z178 68) 72),(R u72 (R u68 Z178 68) 72)⟩,⟨Z1347,(R Z5077 u96 96),Z1347,Z1347⟩,⟨Z2211,(R (R (R Z5722 u60 60) u96 96) u124 124),Z2211,Z2211⟩,⟨(R Z3020 u60 60),Z7244,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z533,(R Z4378 u96 96),Z533,Z533⟩,⟨(R u29 Z1483 29),(R (R Z5219 u60 60) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R Z6092 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7543 u104 104),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨Z724,(R (R Z4682 u60 60) u124 124),Z724,Z724⟩,⟨Z1734,(R (R Z5409 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z6494,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3575,Z7785,Z3575,Z3575⟩⟩,⟨⟨(R u68 Z1031 68),(R Z4968 u96 96),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R u39 Z1983 39),Z5567,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u56 Z2750 56),Z6692,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3773⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R Z4178 u60 60) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1375,Z5105,Z1375,Z1375⟩,⟨Z2242,(R Z5752 u96 96),Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7310,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z555,(R Z4470 u96 96),Z555,Z555⟩,⟨Z1500,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z6154 u71 71),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3373,(R Z7606 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u16 Z793 16),Z4731,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1813 u103 103),(R Z5455 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3633,(R Z7811 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4991 u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u56 Z2047 56),(R Z5602 u96 96),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u39 Z2795 39) 56),(R Z6955 u70 70),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3868,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u88 Z1134 88),(R (R Z4999 u60 60) u124 124),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u109 Z2116 109),Z5608,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7021 u70 70),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4190,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1390,Z5114,Z1390,Z1390⟩,⟨Z2249,Z5769,Z2249,Z2249⟩,⟨Z3179,Z7358,Z3179,Z3179⟩⟩,⟨⟨Z561,Z4507,Z561,Z561⟩,⟨(R u29 Z1505 29),Z5280,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2364 109),Z6194,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3385,(R Z7689 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R Z5462 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6568,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3644,Z7819,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z4051,Z35,Z35⟩,⟨(R Z1200 u71 71),Z5024,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2161,(R (R Z5651 u60 60) u124 124),Z2161,Z2161⟩,⟨(R u56 (R Z2865 u24 24) 56),(R Z7092 u71 71),(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z480,(R (R Z4242 u60 60) u124 124),Z480,Z480⟩,⟨Z1414,(R Z5146 u96 96),Z1414,Z1414⟩,⟨Z2281,(R (R Z5814 u60 60) u124 124),Z2281,Z2281⟩,⟨Z3233,Z7494,Z3233,Z3233⟩⟩,⟨⟨Z594,(R (R (R Z4544 u60 60) u96 96) u124 124),Z594,Z594⟩,⟨(R u29 Z1557 29),Z5345,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),Z6350,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3469,Z7734,Z3469,Z3469⟩⟩,⟨⟨Z934,Z4927,Z934,Z934⟩,⟨(R u68 Z1860 68),Z5508,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2604 113),(R Z6610 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3710,Z7850,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1321,(R (R Z5055 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2189,(R (R Z5705 u60 60) u124 124),Z2189,Z2189⟩,⟨(R Z2993 u124 124),(R Z7163 u71 71),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z506,Z4319,Z506,Z506⟩,⟨(R Z1463 u124 124),(R (R Z5190 u60 60) u124 124),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2315 109),Z5868,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3268,Z7532,Z3268,Z3268⟩⟩,⟨⟨Z671,(R (R Z4612 u60 60) u124 124),Z671,Z671⟩,⟨(R Z1628 u24 24),Z5380,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2492 49),Z6406,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3530,Z7767,Z3530,Z3530⟩⟩,⟨⟨Z993,Z4953,Z993,Z993⟩,⟨Z1948,(R Z5536 u96 96),Z1948,Z1948⟩,⟨(R (R Z2680 u120 120) u124 124),Z6660,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u72 (R u68 Z185 68) 72),Z4134,(R u72 (R u68 Z185 68) 72),(R u72 (R u68 Z185 68) 72)⟩,⟨Z1355,Z5090,Z1355,Z1355⟩,⟨Z2225,(R Z5736 u96 96),Z2225,Z2225⟩,⟨Z3037,Z7261,Z3037,Z3037⟩⟩,⟨⟨Z541,(R Z4428 u96 96),Z541,Z541⟩,⟨(R u93 Z1488 93),Z5234,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2332 45),(R Z6115 u71 71),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R Z4699 u60 60) u124 124),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨Z1760,Z5419,Z1760,Z1760⟩,⟨(R u113 Z2518 113),Z6510,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3594,Z7795,Z3594,Z3594⟩⟩,⟨⟨(R u29 Z1044 29),Z4974,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1998 39),(R (R Z5578 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2779,Z6704,Z2779,Z2779⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z5003 u96 96),Z1160,Z1160⟩,⟨Z2136,Z5620,Z2136,Z2136⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z7045 u71 71) u104 104),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4203,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1395,(R (R Z5124 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2260,(R (R Z5780 u60 60) u124 124),Z2260,Z2260⟩,⟨Z3183,Z7366,Z3183,Z3183⟩⟩,⟨⟨(R u16 Z566 16),(R Z4518 u96 96),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u29 Z1510 29),(R (R Z5295 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6210,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3420,(R Z7706 u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4912,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1824,Z5471,Z1824,Z1824⟩,⟨(R u113 Z2558 113),Z6578,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3671,Z7825,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4056,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),Z5036,(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z2175,(R Z5657 u96 96),Z2175,Z2175⟩,⟨(R u113 Z2921 113),(R (R Z7120 u71 71) u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4247,Z488,Z488⟩,⟨Z1419,(R (R Z5154 u60 60) u124 124),Z1419,Z1419⟩,⟨(R Z2291 u124 124),Z5841,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3242,Z7513,Z3242,Z3242⟩⟩,⟨⟨(R u68 Z605 68),(R Z4550 u96 96),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u29 Z1568 29),Z5354,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u16 Z2442 16),Z6366,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3488,(R Z7741 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z943,Z4932,Z943,Z943⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5516,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2614 113),(R Z6620 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4103,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1327,Z5059,Z1327,Z1327⟩,⟨Z2199,(R Z5712 u96 96),Z2199,Z2199⟩,⟨Z2997,(R Z7207 u104 104),Z2997,Z2997⟩⟩,⟨⟨Z510,Z4336,Z510,Z510⟩,⟨(R u29 Z1470 29),Z5198,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R Z6046 u70 70),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u56 Z3278 56),Z7536,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z688,Z4654,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5388,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),(R Z6420 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,(R Z7772 u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u88 Z1022 88),Z4959,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5541 u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u113 Z2719 113),Z6672,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4148 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨Z2235,(R Z5741 u96 96),Z2235,Z2235⟩,⟨(R Z3047 u124 124),(R Z7268 u104 104),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z545,Z4447,Z545,Z545⟩,⟨(R u93 Z1492 93),Z5253,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2336 45),(R Z6132 u71 71),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3324,Z7559,Z3324,Z3324⟩⟩,⟨⟨(R u16 Z780 16),Z4706,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z6534,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3614,(R Z7803 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4980 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u39 Z2032 39),(R (R Z5585 u60 60) u124 124),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R Z2783 u120 120),(R (R Z6887 u70 70) u71 71),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1171 u24 24),(R (R (R Z5009 u60 60) u96 96) u124 124),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2150,Z5633,Z2150,Z2150⟩,⟨(R u56 Z2845 56),(R Z7084 u71 71),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z455,Z4219,Z455,Z455⟩,⟨Z1406,Z5133,Z1406,Z1406⟩,⟨(R Z2266 u60 60),Z5788,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3202,(R Z7373 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u16 Z572 16),(R Z4528 u96 96),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1534 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z6232,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3430,Z7714,Z3430,Z3430⟩⟩,⟨⟨Z900,(R (R Z4918 u60 60) u124 124),Z900,Z900⟩,⟨Z1832,Z5479,Z1832,Z1832⟩,⟨(R u49 Z2579 49),Z6586,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3677,Z7835,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4066,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u93 Z1292 93),Z5042,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2180,Z5666,Z2180,Z2180⟩,⟨Z2965,(R Z7139 u71 71),Z2965,Z2965⟩⟩,⟨⟨Z496,Z4276,Z496,Z496⟩,⟨Z1430,(R (R Z5162 u60 60) u124 124),Z1430,Z1430⟩,⟨(R u45 Z2297 45),(R (R Z5850 u60 60) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3255,Z7518,Z3255,Z3255⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4579 u60 60) u124 124),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1592 93),(R Z5368 u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2467,(R Z6370 u104 104),Z2467,Z2467⟩,⟨Z3498,(R Z7747 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z962,Z4940,Z962,Z962⟩,⟨Z1924,Z5522,Z1924,Z1924⟩,⟨Z2628,Z6632,Z2628,Z2628⟩,Z3726⟩⟩,⟨⟨⟨(R u72 (R u68 Z172 68) 72),(R (R Z4111 u60 60) u124 124),(R u72 (R u68 Z172 68) 72),(R u72 (R u68 Z172 68) 72)⟩,⟨Z1336,Z5068,Z1336,Z1336⟩,⟨Z2207,(R Z5718 u96 96),Z2207,Z2207⟩,⟨Z3012,Z7211,Z3012,Z3012⟩⟩,⟨⟨Z518,(R (R Z4358 u60 60) u124 124),Z518,Z518⟩,⟨(R u29 Z1474 29),Z5213,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2323 109),(R Z6078 u70 70),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3293,(R Z7540 u104 104),Z3293,Z3293⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),(R (R Z4664 u60 60) u124 124),(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5401,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3564,Z7782,Z3564,Z3564⟩⟩,⟨⟨(R u88 Z1026 88),Z4964,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u39 Z1978 39),Z5554,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u56 Z2746 56),Z6685,(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3764⟩⟩,⟨⟨⟨Z265,Z4168,Z265,Z265⟩,⟨Z1369,Z5101,Z1369,Z1369⟩,⟨Z2239,(R Z5746 u96 96),Z2239,Z2239⟩,⟨Z3051,Z7285,Z3051,Z3051⟩⟩,⟨⟨Z550,(R (R Z4459 u60 60) u124 124),Z550,Z550⟩,⟨(R u93 Z1497 93),(R Z5261 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R Z6146 u71 71),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3335,(R Z7580 u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4726 u60 60) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1789,Z5442,Z1789,Z1789⟩,⟨(R u49 Z2528 49),Z6542,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3619,(R Z7807 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z1101,Z4986,Z1101,Z1101⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5597,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨Z2787,(R (R Z6951 u70 70) u104 104),Z2787,Z2787⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3884,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1178 88),Z5016,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2156,(R (R Z5644 u60 60) u124 124),Z2156,Z2156⟩,⟨(R u56 Z2854 56),(R Z7088 u71 71),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z471,Z4231,Z471,Z471⟩,⟨Z1410,(R Z5141 u96 96),Z1410,Z1410⟩,⟨Z2270,Z5802,Z2270,Z2270⟩,⟨Z3209,Z7386,Z3209,Z3209⟩⟩,⟨⟨Z581,(R Z4535 u96 96),Z581,Z581⟩,⟨Z1553,Z5322,Z1553,Z1553⟩,⟨(R u45 Z2398 45),(R Z6264 u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3458,Z7726,Z3458,Z3458⟩⟩,⟨⟨Z930,Z4922,Z930,Z930⟩,⟨(R u68 Z1853 68),(R (R Z5500 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u49 Z2590 49),Z6600,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3686,Z7844,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4079 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1309,(R (R Z5048 u60 60) u124 124),Z1309,Z1309⟩,⟨Z2185,(R (R Z5695 u60 60) u124 124),Z2185,Z2185⟩,⟨Z2989,(R (R Z7149 u71 71) u104 104),Z2989,Z2989⟩⟩,⟨⟨Z500,Z4294,Z500,Z500⟩,⟨Z1453,(R (R Z5180 u60 60) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2306 45),(R (R Z5860 u60 60) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3263,Z7524,Z3263,Z3263⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4596,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1604 u96 96),Z5375,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R Z2484 u80 80),Z6378,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3505,Z7755,Z3505,Z3505⟩⟩,⟨⟨Z986,Z4947,Z986,Z986⟩,⟨Z1940,Z5531,Z1940,Z1940⟩,⟨(R (R Z2676 u120 120) u124 124),Z6652,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩,Z3732⟩⟩,⟨⟨⟨(R u72 (R u68 Z179 68) 72),Z4122,(R u72 (R u68 Z179 68) 72),(R u72 (R u68 Z179 68) 72)⟩,⟨Z1348,Z5078,Z1348,Z1348⟩,⟨Z2212,(R Z5723 u96 96),Z2212,Z2212⟩,⟨(R Z3021 u60 60),Z7251,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z534,Z4402,Z534,Z534⟩,⟨(R u93 Z1484 93),Z5220,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2328 109),(R Z6100 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7544 u104 104),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u16 Z729 16),(R (R Z4683 u60 60) u124 124),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1735,Z5410,Z1735,Z1735⟩,⟨(R u113 Z2514 113),Z6498,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3581,Z7786,Z3581,Z3581⟩⟩,⟨⟨(R u88 (R u68 Z1032 68) 88),Z4969,(R u88 (R u68 Z1032 68) 88),(R u88 (R u68 Z1032 68) 88)⟩,⟨(R u39 Z1984 39),(R (R Z5569 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2754,Z6697,Z2754,Z2754⟩,Z3793⟩⟩,⟨⟨⟨(R Z273 u8 8),(R (R Z4179 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1377,Z5108,Z1377,Z1377⟩,⟨Z2243,Z5755,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7311,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z556,Z4487,Z556,Z556⟩,⟨(R u29 Z1501 29),(R Z5266 u96 96),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z6156 u71 71),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3375,(R Z7608 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u16 Z796 16),Z4904,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1814 u103 103),(R Z5457 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2550 113),Z6552,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3635,(R Z7813 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z1119 u24 24),Z4992,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2084 45),(R Z5603 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2796 56),(R Z6986 u70 70),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3856⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25554 ok25554)
