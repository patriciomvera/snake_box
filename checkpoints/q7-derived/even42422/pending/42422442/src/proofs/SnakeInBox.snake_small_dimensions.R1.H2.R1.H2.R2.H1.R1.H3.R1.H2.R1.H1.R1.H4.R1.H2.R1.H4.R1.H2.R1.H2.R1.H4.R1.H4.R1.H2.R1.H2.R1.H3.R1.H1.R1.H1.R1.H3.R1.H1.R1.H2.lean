import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 88859811120682653817520134) (lf 13087211598) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1144030862041055260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 1130504671606538262) (lf 15906709733) (lf 15906709733))) (node (node (lf 7305658333200028598407) (lf 3547567) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 79173159682064) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980237) (lf 7822230227550390878248) (lf 13758980237) (lf 13758980237)) (node (lf 9224444023324234301610) (lf 1130538758749208632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 3195253) (lf 87420906365063) (lf 87420906365063)) (node (lf 65424633258023) (lf 112161863598126) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003847) (lf 95665834098734) (lf 65426781003847) (lf 65426781003847)) (node (lf 16175194345) (lf 7969669056758351577100) (lf 16175194345) (lf 16175194345))) (node (node (lf 118209782145159) (lf 14227767331) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389140541) (lf 131955623329876) (lf 8389140541) (lf 8389140541)) (node (lf 1663131) (lf 1144046255204073568) (lf 1663131) (lf 1663131)) (node (lf 1144050111280234678) (lf 108863999754296) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1204363) (lf 3211543) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 105562780467216) (lf 1384489) (lf 1384489)) (node (lf 963880284776317062) (lf 756691607138664478) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 882795697320525860) (lf 7986864231) (lf 7986864231))) (node (node (lf 900799099506311300) (lf 3293523) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260774) (lf 983068) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 61028197523471) (lf 963862685006020648) (lf 61028197523471) (lf 61028197523471)) (node (lf 110016824868412175078228012) (lf 1130531064315183192) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9731956873) (lf 3506557) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925158) (lf 131953475846196) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116066455) (lf 1144013269855109172) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880275) (lf 101164599672846) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478164998020038606860) (lf 17046683683) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 1015928) (lf 4228309023) (lf 4228309023)) (node (lf 6510338127) (lf 16845438984) (lf 6510338127) (lf 6510338127)) (node (lf 13872496543862660726840) (lf 8707755016679445807160) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 128104447402121) (lf 79172890492944) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 819742000042917918) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841))) (node (node (lf 42333143965709) (lf 3375457) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 10604183582) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 783720899605282860) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856897071) (lf 1130538762373087342) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161436819) (lf 900827137522073616) (lf 14161436819) (lf 14161436819)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769417) (lf 954873080487510088) (lf 66526963769417) (lf 66526963769417)) (node (lf 134706483601589) (lf 90170020102166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 954870334661230632) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 954855485616750620) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556818520) (lf 10403020812) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884496544902529086) (lf 9003074066341757288518) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1543626759) (lf 3522869) (lf 1543626759) (lf 1543626759)) (node (lf 15772000427) (lf 6641611572038928285712) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906121) (lf 6641602578033813061672) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789404841) (lf 16846258284) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 918828891447050372) (lf 3260777) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702591025301) (lf 100067101294636) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771155) (lf 1144008871808794668) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203907735727) (lf 7305739390291907379208) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116560313360516) (lf 11678277678) (lf 116560313360516) (lf 116560313360516)) (node (lf 1548443) (lf 116561923440716) (lf 1548443) (lf 1548443)) (node (lf 778267) (lf 1144031961552699470) (lf 778267) (lf 778267)) (node (lf 66528440148023) (lf 118758262374436) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 125906229469349) (lf 819750800632234030) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 954862082686615580) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 10403086356) (lf 1925283) (lf 1925283)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 3195149) (lf 286727) (lf 286727)) (node (lf 127005338443943) (lf 117660831383638) (lf 127005338443943) (lf 127005338443943)) (node (lf 47834058006599) (lf 8322285596) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443613413) (lf 1130522263792844822) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740061023700435124228) (lf 3293509) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810447) (lf 11543085084) (lf 61026049810447) (lf 61026049810447)) (node (lf 15906480325) (lf 7379517376979811090472) (lf 15906480325) (lf 15906480325)) (node (lf 62129722712109) (lf 1130533261996294212) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 96217938911367) (lf 3252619) (lf 96217938911367) (lf 96217938911367)) (node (lf 93696104730989123407855654) (lf 11677728814) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 7527091336166825705524) (lf 65426780905495) (lf 65426780905495)) (node (lf 16175177961) (lf 118756651761676) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870385950048390) (lf 786467) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094009373) (lf 14362083414) (lf 4094009373) (lf 4094009373)) (node (lf 8389402717) (lf 1144046255204171888) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 135252279214136) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174537) (lf 116557896908816) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 6641611579735509680158) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1130537657895387172) (lf 7986798631) (lf 7986798631))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959233624260750) (lf 94568603549726) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339913230) (lf 7896161319033439420456) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 132507057823949) (lf 1130537661385048152) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731940489) (lf 3408255) (lf 9731940489) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 105565330604086) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076770979996205891734) (lf 9371846809433940754486) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007157) (lf 127552879132686) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399822) (lf 112163272884252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523341855) (lf 783713199668314140) (lf 8523341855) (lf 8523341855)) (node (lf 8523604055) (lf 1130522262853320712) (lf 8523604055) (lf 8523604055)) (node (lf 1040507) (lf 9076897063737167347768) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 6715326490739862650896) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 86867861684254) (lf 13490512009) (lf 13490512009)) (node (lf 57731139051561) (lf 1130538757541249062) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (node (lf 64325255864341) (lf 95668786282536) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309215443) (lf 819749698503360556) (lf 16309215443) (lf 16309215443)) (node (lf 69826438324303) (lf 90169080578056) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 963877532305375248) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565532897460) (lf 12885884992) (lf 105565532897460) (lf 105565532897460)) (node (lf 12691900407449987481672) (lf 1080973869248675912) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 134706416484532) (lf 108861718052886) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 1351843) (lf 92369916493864) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 819749693805658140) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 891797947766325260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 17114783983))) (node (node (node (lf 4764917767) (lf 3178809) (lf 4764917767) (lf 4764917767)) (node (lf 59926403964941) (lf 783705508321542160) (lf 59926403964941) (lf 59926403964941)) (node (lf 7181295691) (lf 774711503206318120) (lf 7181295691) (lf 7181295691)) (node (lf 132506789159081) (lf 16846323828) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 43431850270727) (lf 3195245) (lf 43431850270727) (lf 43431850270727)) (node (lf 6936804533563976614036) (lf 11543363628) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 9371756733043346669614) (lf 134704738771093) (lf 134704738771093)) (node (lf 1080995317913796782) (lf 7969876220142187741192) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 47832446984211) (lf 13087703092) (lf 47832446984211) (lf 47832446984211)) (node (lf 1564827) (lf 13691191372) (lf 1564827) (lf 1564827)) (node (lf 1810643) (lf 139646433460302) (lf 1810643) (lf 1810643)) (node (lf 69826975162423) (lf 134151425392676) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 125906229436549) (lf 954862087988478004) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943860034904130) (lf 100063880069148) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1130511268542185492) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3293443)))) (node (node (node (node (lf 1138821) (lf 3408145) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 10939760760) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768226848834) (lf 1144046255204073500) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443547813) (lf 1071941933532561430) (lf 16443547813) (lf 16443547813))) (node (node (lf 9740205152083120300038) (lf 3260743) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11142328850567594852366) (lf 12885426204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 130306960629957) (lf 900812289685913640) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 1107993270875504708) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 783713206245908618) (lf 3449251) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 135802102669463) (lf 139649654702126) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804653084887) (lf 7896107282434980642868) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986913395) (lf 9076770938758344933388) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 16107044899) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 139652339056726) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 135250333098102) (lf 6241820701) (lf 6241820701)) (node (lf 66528440295481) (lf 127557845188696) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483101701) (lf 3522845) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999397) (lf 9664659472) (lf 57728185999397) (lf 57728185999397)) (node (lf 57730333745223) (lf 783713204634501150) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1130504672680280102) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 3211609) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 105563719991326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16174882961) (lf 963862687556223016) (lf 16174882961) (lf 16174882961)) (node (lf 1080994218402152652) (lf 1130534363923857512) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1543675923) (lf 1597475) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136309) (lf 116560447045686) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287348821) (lf 963870383869182006) (lf 53332287348821) (lf 53332287348821)) (node (lf 68727329415221) (lf 8781532962685419290638) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12819095695) (lf 1080971123556745246) (lf 12819095695) (lf 12819095695)) (node (lf 17114341567) (lf 86867861291036) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 1130537656016338952) (lf 8523603999) (lf 8523603999)) (node (lf 2056427) (lf 9002902928456405270596) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (node (lf 8560118005452542083208) (lf 6641584550441164013584) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14564270277) (lf 954849990474891294) (lf 14564270277) (lf 14564270277)) (node (lf 66527500509225) (lf 16845930564) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112711552835723) (lf 3195235) (lf 112711552835723) (lf 112711552835723)) (node (lf 93091568025198314593337364) (lf 11274928168) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135158293) (lf 954857685445673004) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826438291503) (lf 8707601867903835865096) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10182981059645083369476) (lf 1335324) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 499739) (lf 116561655005256) (lf 499739) (lf 499739)) (node (lf 14564376776) (lf 954875279510765644) (lf 14564376776) (lf 14564376776)) (node (lf 2023543) (lf 130851950936086) (lf 2023543) (lf 2023543))) (node (node (lf 1351717) (lf 900827139401121836) (lf 1351717) (lf 1351717)) (node (lf 1581245) (lf 1144008871808172060) (lf 1581245) (lf 1581245)) (node (lf 1876163) (lf 1107970729880502284) (lf 1876163) (lf 1876163)) (lf 2081008))) (node (node (node (lf 11208302727) (lf 3506491) (lf 11208302727) (lf 11208302727)) (node (lf 11068532865973856059404) (lf 900799098633388048) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1053954476615417994) (lf 7822203205952626606120) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1049465172316979368) (lf 1130512370469748792) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 25840603750411) (lf 3285391) (lf 25840603750411) (lf 25840603750411)) (node (lf 9002857884217955877012) (lf 131952938975276) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406036) (lf 819750798014988334) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1974385) (lf 7969885227341442498568) (lf 1974385) (lf 1974385))) (node (node (lf 10256777044238822162438) (lf 12886237248) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 14362001486) (lf 2056371) (lf 2056371)) (node (lf 1827027) (lf 116556286394452) (lf 1827027) (lf 1827027)) (node (lf 140204310421687) (lf 8707745998485074772004) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 8412526037914533249156) (lf 954870335600754742) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 112158239719452) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130537656821645332) (lf 7047258181) (lf 7047258181)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 1138823) (lf 1138823)) (node (lf 8486322024707362447522) (lf 94567664025616) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023060679) (lf 6346436652957855711262) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449944167) (lf 11007123492) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454789) (lf 3490125) (lf 92918464454789) (lf 92918464454789)) (node (lf 131403384971431) (lf 14227767324) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 900812292504485928) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792429613) (lf 1130531063107223622) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9346855575561) (lf 3391869) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 12080234548) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804250415255) (lf 954862083492184116) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986896947) (lf 81373390077966) (lf 7986896947) (lf 7986896947))) (node (node (lf 1269899) (lf 1015843) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 17046683744) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 1130485978969063432) (lf 14832804045) (lf 14832804045)) (node (lf 66528305946681) (lf 129757942218856) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630618117) (lf 3473695) (lf 4630618117) (lf 4630618117)) (node (lf 92919941079177) (lf 774698303697944592) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 810734800788160542) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911015) (lf 1130522264866586662) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740957888523) (lf 3391835) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282388627) (lf 116558836432926) (lf 12282388627) (lf 12282388627)) (node (lf 16107765904) (lf 1144006672785342504) (lf 16107765904) (lf 16107765904)) (node (lf 1080994217999302828) (lf 1130537662727225452) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 878296495001272336) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023605) (lf 139650191573046) (lf 66524816023605) (lf 66524816023605)) (node (lf 66526426882121) (lf 1144019866924728384) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528305913909) (lf 134150351650836) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12886196368) (lf 900812289282998307) (lf 12886196368) (lf 12886196368)) (node (lf 12819226783) (lf 1144001175226662940) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348696) (lf 1130484879725854732) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14020088513050138345532) (lf 9003074065242245660740) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 1006706695) (lf 1006706695)) (node (lf 3154485291) (lf 756683910557270032) (lf 3154485291) (lf 3154485291)) (node (lf 119310502109321) (lf 86869472444446) (lf 119310502109321) (lf 119310502109321)) (node (lf 108807751456828358694338600) (lf 16846094424) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112711552835717) (lf 3342691) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702322573461) (lf 11275305000) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 94566053838892) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735787) (lf 101164197019656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 116558232961156) (lf 11543085091) (lf 116558232961156) (lf 116558232961156)) (node (lf 94905178124558540946620442) (lf 13422755912) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761931) (lf 1080976069077368908) (lf 761931) (lf 761931)) (node (lf 69827109511255) (lf 7969741127546529169444) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 99517413531813) (lf 954870334929666092) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 95665565057052) (lf 581699) (lf 581699)) (node (lf 1892547) (lf 972862741193359374) (lf 1892547) (lf 1892547)) (lf 1966272))) (node (node (node (lf 13355835527) (lf 3408193) (lf 13355835527) (lf 13355835527)) (node (lf 846771849111306380) (lf 954842294161932304) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12249124504285601153092) (lf 9371729708147047514152) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040960235) (lf 1071957876786708536) (lf 16040960235) (lf 16040960235))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 954858784957300782) (lf 1761367) (lf 1761367)) (node (lf 202317723713640) (lf 8560262102494514708488) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 118209782145171) (lf 13691805772) (lf 118209782145171) (lf 118209782145171)) (node (lf 9224227824150015983770) (lf 1015886) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728715) (lf 1144030862041382996) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 118758396592166) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30239724199943) (lf 954875284275494988) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377215173) (lf 6443089948) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693605) (lf 747682760361295894) (lf 7315693605) (lf 7315693605)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 155653) (lf 155653)) (node (lf 88859811120685952352403462) (lf 1080980471888609364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 117656066375708) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 1130511268676403222) (lf 16443580645) (lf 16443580645))) (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 1143993478646038544) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886871749) (lf 810740298346299432) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 1130512371275055172) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 3309941) (lf 96216999387271) (lf 96216999387271)) (node (lf 65424633258007) (lf 11677581358) (lf 65424633258007) (lf 65424633258007)) (node (lf 47834326425623) (lf 1144009971320422446) (lf 47834326425623) (lf 47834326425623)) (node (lf 16175194345) (lf 90169349013516) (lf 16175194345) (lf 16175194345))) (node (node (lf 819742003734659206) (lf 14228414548) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094074925) (lf 14228062292) (lf 4094074925) (lf 4094074925)) (node (lf 9224371956932425629850) (lf 8322482272) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1112522164304265398) (lf 118759604551736) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 1335435) (lf 3277079) (lf 1335435) (lf 1335435)) (node (lf 31338833174565) (lf 109960827043856) (lf 31338833174565) (lf 31338833174565)) (node (lf 1035937878814244998) (lf 774706002561171486) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 891802896575283236) (lf 7449927751) (lf 7449927751))) (node (node (lf 900812293645844612) (lf 3342675) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 1015836) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879339946054) (lf 92365419823144) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057873101) (lf 1130533263338471512) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956873) (lf 3539325) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651925142) (lf 12080578612) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061571270) (lf 1144013269855305780) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880243) (lf 107761669537806) (lf 16577880243) (lf 16577880243))) (node (node (lf 1302559) (lf 92369915805724) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 17046683768) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1130504670667014152) (lf 8523620447) (lf 8523620447)) (node (lf 13872496542763149099064) (lf 8560262128882793775160) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 79173158928400) (lf 101716168319113) (lf 101716168319113)) (node (lf 110514274869385) (lf 918821193724297246) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642343) (lf 1130534359494672422) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 42334217707533) (lf 3408225) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987412501) (lf 10604216350) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430150867) (lf 9371729710346070769708) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574799) (lf 1108019659154571380) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7748434236364146507923) (lf 918841536031588368) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974313) (lf 117660629778496) (lf 101717107974313) (lf 101717107974313)) (node (lf 103972048137830297584173128) (lf 963880279473832008) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 134705544077493) (lf 91269531746326) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 319523) (lf 92365419511843) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 92365419511836) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 193520556802136) (lf 16845471756) (lf 193520556802136) (lf 193520556802136)) (node (lf 14093884496544902398014) (lf 9003056061838852423768) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 2617368583) (lf 2617368583)) (node (lf 11745452171) (lf 6715398548333900709904) (lf 11745452171) (lf 11745452171)) (node (lf 8560262138234951729288) (lf 7822194198753371848744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 15973179502) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918828891648401540) (lf 3309929) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915996881045) (lf 105564659515436) (lf 103915996881045) (lf 103915996881045)) (node (lf 134705007239381) (lf 1144008871808827436) (lf 134705007239381) (lf 134705007239381)) (node (lf 140203773485231) (lf 7969822176946659196936) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1237015) (lf 13087653934) (lf 1237015) (lf 1237015)) (node (lf 2056381) (lf 117661435084876) (lf 2056381) (lf 2056381)) (node (lf 680011) (lf 8053850190) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 127554355527716) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 125905424130181) (lf 954870335063883822) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 98962489376796) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 16845537300) (lf 1990851) (lf 1990851)) (lf 3227907)))) (node (node (node (node (lf 548871) (lf 3162383) (lf 548871) (lf 548871)) (node (lf 100616656707719) (lf 139648916504672) (lf 100616656707719) (lf 100616656707719)) (node (lf 56630687948871) (lf 139646433230876) (lf 56630687948871) (lf 56630687948871)) (node (lf 15906676933) (lf 1044920335768289302) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205138888510980100) (lf 3342661) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 61026049777679) (lf 11677319196) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758931085) (lf 819747497601056808) (lf 13758931085) (lf 13758931085)) (node (lf 68726792478797) (lf 1071964473856475204) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 6420178585566483398790) (lf 3277175) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 93696104730989123407855638) (lf 131953073193006) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 819754093462863924) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1974509) (lf 8560117989505461846028) (lf 1974509) (lf 1974509))) (node (node (lf 963870386419851398) (lf 1335392) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8389107757) (lf 131955757547606) (lf 8389107757) (lf 8389107757)) (node (lf 6510321693) (lf 85221547401228) (lf 6510321693) (lf 6510321693)) (node (lf 66528440393817) (lf 118760409858116) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1089541) (lf 3440925) (lf 1089541) (lf 1089541)) (node (lf 57728185999399) (lf 117657408552976) (lf 57728185999399) (lf 57728185999399)) (node (lf 48933166964805) (lf 6715398556030482104350) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130538757407031332) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 95668115193886) (lf 1466419) (lf 1466419)) (node (lf 16174915785) (lf 954855486422417448) (lf 16174915785) (lf 16174915785)) (node (lf 132507057823917) (lf 1108004265991782488) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1187981) (lf 3473791) (lf 1187981) (lf 1187981)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061472918) (lf 100063880265782) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727597867123) (lf 129751902421006) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 86441664369572064459407374) (lf 13087014940) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575607) (lf 819741997224149020) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1130531058946473992) (lf 6376054815) (lf 6376054815)) (node (lf 1007731) (lf 7969885260326791331908) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 711647914015047696) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 86869472296990) (lf 128107668906183) (lf 128107668906183)) (node (lf 66528037642313) (lf 12349300792) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 81000834017446539126980612) (lf 3514795) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64324987297813) (lf 98967321215016) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134419) (lf 918828888426643500) (lf 14430134419) (lf 14430134419)) (node (lf 69826438324271) (lf 6789140484234552836104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29139004465157) (lf 1080971122617221136) (lf 29139004465157) (lf 29139004465157)) (node (lf 101717040857256) (lf 12885917760) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311441764553) (lf 109959216627784) (lf 119311441764553) (lf 119311441764553)) (node (lf 1103514964915290292) (lf 118757322850326) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1368227) (lf 1144006675268616232) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 94564442800156) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892581) (lf 972862741059141644) (lf 1892581) (lf 1892581)) (lf 17114783967))) (node (node (node (lf 4765048839) (lf 3277113) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7822230214356251344912) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 9371720700947792756776) (lf 5302214667) (lf 5302214667)) (node (lf 1080992019110461640) (lf 16510050422) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 25840603766799) (lf 3244397) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 116559775957036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470204565) (lf 819750794927980590) (lf 134704470204565) (lf 134704470204565)) (node (lf 1144046262788374702) (lf 8560172030501967134728) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 30238650327047) (lf 12214255651) (lf 30238650327047) (lf 30238650327047)) (node (lf 2056383) (lf 13691224140) (lf 2056383) (lf 2056383)) (node (lf 1810635) (lf 963886876543598676) (lf 1810635) (lf 1810635)) (node (lf 69826975031351) (lf 135250937036836) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 6641602578041397330052) (lf 954870335466537012) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 1144014369366392860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1130512368053829652) (lf 1876069) (lf 1876069)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 9663905808) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217785703672605851654) (lf 8322482204) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369543845) (lf 1130534358420930582) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205152083120300036) (lf 3293511) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11142328850567594819598) (lf 13422362652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 7822320299542938452008) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 1130538759554515012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 783713206245908614) (lf 3187075) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 100617327796375) (lf 105565196386356) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610110881943) (lf 900818889574252596) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852679251) (lf 9003056020057410568204) (lf 7852679251) (lf 7852679251))) (node (node (lf 253979) (lf 983075) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 16107044960) (lf 12685058221) (lf 12685058221)) (node (lf 8389369933) (lf 1130480481410842632) (lf 8389369933) (lf 8389369933)) (node (lf 66528440164409) (lf 129756868477016) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4630585349) (lf 3359007) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9664692240) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166964745) (lf 783713204902936606) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1130511269750145062) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3277145) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 109961766567966) (lf 12282405043) (lf 12282405043)) (node (lf 16107798728) (lf 1080956277062631464) (lf 16107798728) (lf 16107798728)) (node (lf 1080994218402152620) (lf 1130537662458789992) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3422724115) (lf 116561319460899) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 12214599734) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526426882133) (lf 963870384137617462) (lf 66526426882133) (lf 66526426882133)) (node (lf 68727597867093) (lf 7969885230639977381902) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14966579343) (lf 774711505823563816) (lf 14966579343) (lf 14966579343)) (node (lf 12819292335) (lf 1080950779503951900) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1130538755527983112) (lf 17114587351) (lf 17114587351)) (node (lf 14020088513050675347548) (lf 8560262135479863541828) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962468488) (lf 756683907470262288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012101) (lf 954849990743326750) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487820872) (lf 13288824902) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 95117487743109) (lf 3228003) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973740197) (lf 116559507521576) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610181) (lf 954857687324721196) (lf 64327403610181) (lf 64327403610181)) (node (lf 61029808201775) (lf 9002749773083725561864) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 117110136283283) (lf 548892) (lf 117110136283283) (lf 117110136283283)) (node (lf 516139) (lf 117661166649416) (lf 516139) (lf 516139)) (node (lf 14564360392) (lf 1080976068271931468) (lf 14564360392) (lf 14564360392)) (node (lf 69827109511283) (lf 134150485868566) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 29140078370853) (lf 918828892922937388) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581241) (lf 810743593928343580) (lf 1581241) (lf 1581241)) (node (lf 1876131) (lf 738675560569667598) (lf 1876131) (lf 1876131)) (lf 17047617728))) (node (node (node (lf 13355786375) (lf 3522875) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 918813497142902800) (lf 130303739125925) (lf 130303739125925)) (node (lf 1679437) (lf 783718700582027304) (lf 1679437) (lf 1679437)) (node (lf 1080992019110232232) (lf 1130522266074546232) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 25840603750407) (lf 3375473) (lf 25840603750407) (lf 25840603750407)) (node (lf 9002857885867424645268) (lf 11543707692) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9002984002601856041108) (lf 9371765740242601426990) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 62129856946281) (lf 8560181037701221892104) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 84023517546408279781031942) (lf 13422362659) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1400987) (lf 786510) (lf 1400987) (lf 1400987)) (node (lf 1827019) (lf 116556554829908) (lf 1827019) (lf 1827019)) (node (lf 135805995245751) (lf 8707755005684329529380) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 8412526040113556504708) (lf 954870336271843392) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 112158508154908) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1130538756333289492) (lf 7047258149) (lf 7047258149)) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 95667175669776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118210990497927) (lf 7379454321087469649950) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986815079) (lf 11006861348) (lf 7986815079) (lf 7986815079))) (node (node (lf 110512261111941) (lf 3359055) (lf 110512261111941) (lf 110512261111941)) (node (lf 105015105872015) (lf 14362001436) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 900812292772921384) (lf 43435743043599) (lf 43435743043599)) (node (lf 68726792233005) (lf 1130537660177088582) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 149534722342924) (lf 3416479) (lf 149534722342924) (lf 149534722342924)) (node (lf 135802505322663) (lf 116560312827956) (lf 135802505322663) (lf 135802505322663)) (node (lf 118211661586583) (lf 963869284357554228) (lf 118211661586583) (lf 118211661586583)) (node (lf 111830139851395719213236274) (lf 82472901722126) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10478020865789331144716) (lf 1335420) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592287) (lf 16107110512) (lf 4362592287) (lf 4362592287)) (node (lf 14832795852) (lf 1130493675550572552) (lf 14832795852) (lf 14832795852)) (node (lf 66527500640313) (lf 135255500439656) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 2483200005) (lf 2483200005)) (node (lf 128104447402149) (lf 819734300642738192) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 810734802398773278) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1044926383417786406) (lf 16577781959) (lf 16577781959))) (node (node (lf 42333143932939) (lf 3440987) (lf 42333143932939) (lf 42333143932939)) (node (lf 16308953267) (lf 117658348077086) (lf 16308953267) (lf 16308953267)) (node (lf 5839167571) (lf 92367299215400) (lf 5839167571) (lf 5839167571)) (node (lf 1957999) (lf 1099009161364930670) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 878297594512916496) (lf 12013707411) (lf 12013707411)) (node (lf 66524279119913) (lf 109964048269376) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287332425) (lf 918844281589432392) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727329169461) (lf 9002839851673342902292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1294480) (lf 900812295390167080) (lf 1294480) (lf 1294480)) (node (lf 17114325167) (lf 774711497837576220) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 698140415009931276) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 114852565098911132447113276) (lf 8560262136579375169606) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543577607) (lf 3506479) (lf 1543577607) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 6715389541134645952528) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638143177) (lf 86869741076510) (lf 15638143177) (lf 15638143177)) (node (lf 108807751488355205487591464) (lf 15570526312) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 774698310208405636) (lf 3178857) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103916265447573) (lf 139649252048936) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632900) (lf 94566322274348) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507192090799) (lf 118756383326216) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 116560313360530) (lf 11544059948) (lf 116560313360530) (lf 116560313360530)) (node (lf 1564861) (lf 13422788680) (lf 1564861) (lf 1564861)) (node (lf 778323) (lf 1144026463994871884) (lf 778323) (lf 778323)) (node (lf 69827109511223) (lf 101166076067876) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 95119098552453) (lf 1080971124496269356) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 95665833492508) (lf 614467) (lf 614467)) (node (lf 1892515) (lf 1130485979774369812) (lf 1892515) (lf 1892515)) (lf 3162371))) (node (node (node (lf 11208417415) (lf 3440961) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877763674276) (lf 79173159485456) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12249124504285601153036) (lf 6715425583125804515368) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 1130534360702631992) (lf 15906726059) (lf 15906726059))) (node (node (lf 81605370723237347941498886) (lf 3359091) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 65424767508519) (lf 100067235512366) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426915254343) (lf 954858786567913518) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192107241) (lf 8707836055084459556872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100615985488007) (lf 639011) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362575925) (lf 17046683726) (lf 4362575925) (lf 4362575925)) (node (lf 2056403) (lf 117656066654294) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 127554489745446) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 56628540203047) (lf 112163273244748) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377247941) (lf 8322138140) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 1130494776001740822) (lf 7852564549) (lf 7852564549)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 286725) (lf 286725)) (node (lf 100617059377319) (lf 116559172272212) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412670172895966150788) (lf 131948912312348) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 891797948437413910) (lf 15638241477) (lf 15638241477))) (node (node (lf 22541129293831) (lf 3195205) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 10603446300) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 810740300225347624) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 1130522266879852612) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 96217938927759) (lf 3342709) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 116559910174766) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 1144009971320455214) (lf 65426781003799) (lf 65426781003799)) (node (lf 1974511) (lf 101164465455116) (lf 1974511) (lf 1974511))) (node (node (lf 963857191810515078) (lf 14228676692) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4094074909) (lf 14228095060) (lf 4094074909) (lf 4094074909)) (node (lf 6510321749) (lf 139646433427552) (lf 6510321749) (lf 6510321749)) (node (lf 1144050110474928310) (lf 127555697705016) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1597579) (lf 3326231) (lf 1597579) (lf 1597579)) (node (lf 22542605918217) (lf 112159850332176) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 774706005648179230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 1130512369127571492) (lf 7449927719) (lf 7449927719))) (node (node (lf 900812294115631238) (lf 3391829) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1071961176664260750) (lf 17046683676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12322848423038629232654) (lf 1080956277062484008) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057873069) (lf 1071975468972752984) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1187983) (lf 3359103) (lf 1187983) (lf 1187983)) (node (lf 9076626847213796245654) (lf 12080611380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8191327264458147414166) (lf 1144013269855338548) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16309182643) (lf 108861181181966) (lf 16309182643) (lf 16309182643))) (node (node (lf 10551960965571011592206) (lf 94568939094044) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 17046683772) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 1130511267736879112) (lf 6510338079) (lf 6510338079)) (node (lf 2056315) (lf 9002983986652628320312) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160357) (lf 1143993478645252112) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270279) (lf 954849988058923038) (lf 14564270279) (lf 14564270279)) (node (lf 66528037642341) (lf 1130537658029604902) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 24740957888517) (lf 3440993) (lf 24740957888517) (lf 24740957888517)) (node (lf 31339638464533) (lf 139648580960286) (lf 31339638464533) (lf 31339638464533)) (node (lf 16309199059) (lf 7822230229749414133804) (lf 16309199059) (lf 16309199059)) (node (lf 69826572574767) (lf 1130538762775740532) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1220629) (lf 107212048023568) (lf 1220629) (lf 1220629)) (node (lf 106115288719529) (lf 12885688384) (lf 106115288719529) (lf 106115288719529)) (node (lf 12691792317210438565960) (lf 963880279742267464) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 134706416615636) (lf 101165136543766) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 352291) (lf 107213658783784) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 1080956277062172700) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 828747552983023628) (lf 843877) (lf 843877)) (node (lf 14093884496544365527102) (lf 9076897081329353392216) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4764852231) (lf 3424567) (lf 4764852231) (lf 4764852231)) (node (lf 15772016811) (lf 7822203192758487072784) (lf 15772016811) (lf 15772016811)) (node (lf 1663051) (lf 8855211866882985787432) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 16846274670) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1171471) (lf 3342697) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 109962706092076) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771141) (lf 6715425586424339398702) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773452463) (lf 8707691939896383438856) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 12080021539) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564851) (lf 13690994764) (lf 1564851) (lf 1564851)) (node (lf 104576584825608356753915930) (lf 8322285646) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975260727) (lf 129753378816036) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 99517413499013) (lf 1080971124630487086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 98964368424988) (lf 1728707) (lf 1728707)) (node (lf 1990819) (lf 1130504671472320532) (lf 1990819) (lf 1990819)) (lf 3260675)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 139651063988320) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834057990151) (lf 131949449314332) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676901) (lf 1130531059885998102) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605864921497911300) (lf 3162439) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11142112669538808283150) (lf 12080021532) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15906611405) (lf 819747499211669544) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478765) (lf 1130534361507938372) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 711647915559436422) (lf 3342711) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 101717107859607) (lf 11677925422) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 7896026217641687826484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974505) (lf 9002839847275296391180) (lf 1974505) (lf 1974505))) (node (node (lf 7896026205551422750854) (lf 786499) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389107741) (lf 14362280022) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 1269883) (lf 6241820749) (lf 6241820749)) (node (lf 66528440393785) (lf 118760544075846) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 872488965) (lf 3473693) (lf 872488965) (lf 872488965)) (node (lf 57727112241161) (lf 9664462864) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 7822203200455068467230) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 11141341222) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3424599) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 98966650126366) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 954855488033030184) (lf 13758963857) (lf 13758963857)) (node (lf 132507057627309) (lf 1130538760896692312) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (node (lf 35737953558581) (lf 112162400469046) (lf 35737953558581) (lf 35737953558581)) (node (lf 9076798001593970114710) (lf 8855392018564662329398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528306159669) (lf 134149948997646) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10671546511) (lf 774708756708950046) (lf 10671546511) (lf 10671546511)) (node (lf 12953575599) (lf 918821190502694940) (lf 12953575599) (lf 12953575599)) (node (lf 8523604047) (lf 1130533257969762312) (lf 8523604047) (lf 8523604047)) (node (lf 2089211) (lf 8560181070686570725444) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 711647914283483152) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 86869740732446) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642281) (lf 16845832248) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 95117487743115) (lf 3539297) (lf 95117487743115) (lf 95117487743115)) (node (lf 93089501971846011145191444) (lf 109962437656616) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16309182611) (lf 94564443078700) (lf 16309182611) (lf 16309182611)) (node (lf 61030076637231) (lf 7305649318299359805448) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 46732801187861) (lf 107212048367632) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565532897448) (lf 139650862661696) (lf 105565532897448) (lf 105565532897448)) (node (lf 119311374647496) (lf 109959485259848) (lf 119311374647496) (lf 119311374647496)) (node (lf 1103514964915290292) (lf 127553416003606) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1400995) (lf 783720904101576748) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 94566053412892) (lf 12953575609) (lf 12953575609)) (node (lf 1925349) (lf 1130522263121756172) (lf 1925349) (lf 1925349)) (lf 9408965512754617893054))) (node (node (node (lf 9597689991) (lf 3359035) (lf 9597689991) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 810727106085814288) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 6641611585233067819048) (lf 15772262603) (lf 15772262603)) (node (lf 1080992019110461608) (lf 16846340214) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 43432789811215) (lf 3162479) (lf 43432789811215) (lf 43432789811215)) (node (lf 9002857885867424759956) (lf 117659287601196) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9003002018649834406084) (lf 7822239238048180518958) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144046262788341934) (lf 8707745983091911983112) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 47830836371463) (lf 12215148598) (lf 47830836371463) (lf 47830836371463)) (node (lf 1466539) (lf 139651667968076) (lf 1466539) (lf 1466539)) (node (lf 2056413) (lf 963886876812034132) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 7305739405685070168100) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 8412526040113757855906) (lf 98966986227764) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 105561438289948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130522263658627092) (lf 7315726437) (lf 7315726437)) (lf 3326211)))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 1335429) (lf 1335429)) (node (lf 127005338427527) (lf 86871082516496) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821732469624815622) (lf 139646433427484) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9003074085041038983332) (lf 1130537656955863062) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 92918464454791) (lf 3342663) (lf 92918464454791) (lf 92918464454791)) (node (lf 91277957943849737030778894) (lf 13690830876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 7896107275837910876200) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 1130522267014070342) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 783713206178758790) (lf 3219847) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135801968418983) (lf 109963242962996) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415303) (lf 9371846808334429126708) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852679219) (lf 9076842996352382992396) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302683) (lf 1335416) (lf 1302683) (lf 1302683)) (node (lf 105565801316524) (lf 983136) (lf 105565801316524) (lf 105565801316524)) (node (lf 6241755165) (lf 1130481580922486792) (lf 6241755165) (lf 6241755165)) (node (lf 66528306077785) (lf 130856380121176) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1409392645) (lf 3408159) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999369) (lf 139647641436176) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259986953) (lf 9371729702649489375262) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 891803996086911014) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559947) (lf 3342681) (lf 15944059559947) (lf 15944059559947)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 13691846800) (lf 92367030583336) (lf 13691846800) (lf 13691846800)) (node (lf 8855504637150434525356) (lf 1108013062084804712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5570207763) (lf 10939924496) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136297) (lf 12214796342) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287348809) (lf 100063611977782) (lf 53332287348809) (lf 53332287348809)) (node (lf 68727597867061) (lf 82473304375316) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140077751713934) (lf 819747494782369827) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 86869471903772) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 698136016963354636) (lf 14967038111) (lf 14967038111)) (node (lf 14020088513050675347516) (lf 8707836088069808390212) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 7231862348606289805445) (lf 3506477) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1044936279962452104) (lf 7822176171160722800656) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490495625) (lf 9371909846634584522782) (lf 13490495625) (lf 13490495625)) (node (lf 108807751488355205487820840) (lf 16845946950) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112709673787525) (lf 3260771) (lf 112709673787525) (lf 112709673787525)) (node (lf 99517816152213) (lf 11275075624) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 9371900847131911159852) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826438094895) (lf 91268592222216) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283269) (lf 1597468) (lf 117110136283269) (lf 117110136283269)) (node (lf 516123) (lf 13422559304) (lf 516123) (lf 516123)) (node (lf 778333) (lf 112158239883340) (lf 778333) (lf 778333)) (node (lf 66528440377431) (lf 135249997512726) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88255274378863047984037892) (lf 918841537910636588) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 954858784151683100) (lf 1597507) (lf 1597507)) (node (lf 1925351) (lf 10403037198) (lf 1925351) (lf 1925351)) (lf 2080960))) (node (node (node (lf 10134610055) (lf 3350935) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 79173159338000) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928551710789) (lf 783718702192640040) (lf 59928551710789) (lf 59928551710789)) (node (lf 1080992018976014504) (lf 1130531062167699512) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43432789794823) (lf 3408241) (lf 43432789794823) (lf 43432789794823)) (node (lf 1499191) (lf 11543740460) (lf 1499191) (lf 1499191)) (node (lf 9003002017000365523092) (lf 7896107279136445759534) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792662171752) (lf 8707754990291166740488) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 100615985488019) (lf 13423108168) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056363) (lf 16107044942) (lf 2056363) (lf 2056363)) (node (lf 2056415) (lf 116556555026516) (lf 2056415) (lf 2056415)) (node (lf 140204310323415) (lf 9002902910864219226148) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 1144026463994478620) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 738675561106538518) (lf 7852630117) (lf 7852630117)) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 1335431) (lf 1335431)) (node (lf 8486322021408760414342) (lf 98965710602256) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044231) (lf 756691604051656734) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274567) (lf 16845668388) (lf 7047274567) (lf 7047274567))) (node (node (lf 110512261177481) (lf 3457359) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403384938639) (lf 786460) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197556239) (lf 9371846801737359360040) (lf 61028197556239) (lf 61028197556239)) (node (lf 110016824881924623630630988) (lf 1107994370387132486) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 149534722342920) (lf 3441021) (lf 149534722342920) (lf 149534722342920)) (node (lf 135801968320663) (lf 117659824472116) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164759) (lf 98964100350004) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577896691) (lf 90169483231246) (lf 16577896691) (lf 16577896691))) (node (node (lf 10478164980977407000588) (lf 1015875) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8523358271) (lf 16107143280) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 13872496543863466164312) (lf 135255768875116) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3178789) (lf 4630683653) (lf 4630683653)) (node (lf 101716168335497) (lf 954842291477118992) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 9371756724247253647390) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130531060959739942) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 3473755) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308920467) (lf 10603986974) (lf 16308920467) (lf 16308920467)) (node (lf 7718232147) (lf 1144006672785539112) (lf 7718232147) (lf 7718232147)) (node (lf 62129856929871) (lf 1130537662861443182) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 878300893047848976) (lf 14161191059) (lf 14161191059)) (node (lf 66524816023593) (lf 112163071557696) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769429) (lf 7896161336625625464904) (lf 66526963769429) (lf 66526963769429)) (node (lf 112434676557187077582389332) (lf 9002983966861419020308) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1573022) (lf 900827139132686376) (lf 1573022) (lf 1573022)) (node (lf 17114325151) (lf 900812289282998300) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 738675560435449868) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2089087) (lf 8707836089169320017990) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 774698307187736592) (lf 11745468587) (lf 11745468587)) (node (lf 14564270217) (lf 1144001175227400222) (lf 14564270217) (lf 14564270217)) (node (lf 108807751488355205353373736) (lf 16846225512) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 918813498284261508) (lf 3211625) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 95669054717996) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1144008871808598060) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 127552476479496) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 954862087049461892) (lf 13087637548) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548467) (lf 139651399532616) (lf 1548467) (lf 1548467)) (node (lf 778315) (lf 116554675683406) (lf 778315) (lf 778315)) (node (lf 66528440279127) (lf 107763145932836) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 125905692598437) (lf 107213927415852) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 1144009971319816220) (lf 680003) (lf 680003)) (node (lf 1990891) (lf 1130493676355878932) (lf 1990891) (lf 1990891)) (lf 3187075))) (node (node (node (lf 13355901063) (lf 3506497) (lf 13355901063) (lf 13355901063)) (node (lf 1062944631225090188) (lf 1080943083460100112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980293) (lf 7379508369780556333096) (lf 13758980293) (lf 13758980293)) (node (lf 16040943819) (lf 1130537659237564472) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 3506547) (lf 87420906365067) (lf 87420906365067)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106488855) (lf 95665565466670) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194349) (lf 9002983960264349253640) (lf 16175194349) (lf 16175194349))) (node (node (lf 118208171532423) (lf 639043) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575917) (lf 117661971955796) (lf 4362575917) (lf 4362575917)) (node (lf 1728667) (lf 131949449314400) (lf 1728667) (lf 1728667)) (node (lf 1144050111280365782) (lf 134151559610406) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 88859811120685952419553314) (lf 116561319460942) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 117111747289221) (lf 139646433083420) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 10403102742) (lf 7852564517) (lf 7852564517)) (lf 3178761))))) (node (node (node (node (node (lf 155655) (lf 3178765) (lf 155655) (lf 155655)) (node (lf 96218610196615) (lf 116559172304980) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 8053850140) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 1130512368188047382) (lf 15638241445) (lf 15638241445))) (node (node (lf 40133315338247) (lf 3260741) (lf 40133315338247) (lf 40133315338247)) (node (lf 61026049810471) (lf 11274616860) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738501) (lf 9371756729744811786280) (lf 14832738501) (lf 14832738501)) (node (lf 62129722712141) (lf 1130531062973005892) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 96217938911371) (lf 3162487) (lf 96217938911371) (lf 96217938911371)) (node (lf 93694038668630720082395158) (lf 117659421818926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 65427317907527) (lf 7379517383576880857140) (lf 65427317907527) (lf 65427317907527)) (node (lf 16175177961) (lf 107761535320076) (lf 16175177961) (lf 16175177961))) (node (node (lf 963870386419851410) (lf 14362001443) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107765) (lf 139652204838996) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 139646433460320) (lf 6510321741) (lf 6510321741)) (node (lf 9372058511608756486326) (lf 129754720993336) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 3375389) (lf 1335443) (lf 1335443)) (node (lf 57727112241189) (lf 9664315408) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 9371720695450234617886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1130522264732368932) (lf 7986798663) (lf 7986798663))) (node (node (lf 900812294115631236) (lf 3424597) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176664227982) (lf 92369580261406) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12322920488879339945998) (lf 92367030435880) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 130307900154029) (lf 1130534362850115672) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 139650057355316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9076798002144061571222) (lf 900819986267308086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9224480056519836713138) (lf 118756785979406) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960982613777399830) (lf 109964249595932) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523341871) (lf 774706000279355420) (lf 8523341871) (lf 8523341871)) (node (lf 6376054863) (lf 1130512367248523272) (lf 6376054863) (lf 6376054863)) (node (lf 1024123) (lf 9076770962947600744504) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 128104447385737) (lf 6641539514444890226704) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 963857187447881758) (lf 15638012103) (lf 15638012103)) (node (lf 66527500738633) (lf 1107976778201088038) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 42333143932933) (lf 3473761) (lf 42333143932933) (lf 42333143932933)) (node (lf 64325255864357) (lf 94569274638376) (lf 64325255864357) (lf 64325255864357)) (node (lf 14295916691) (lf 810742497369554988) (lf 14295916691) (lf 14295916691)) (node (lf 62129856700463) (lf 78074452492296) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 29139004465171) (lf 954870333050617872) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115288703145) (lf 131954281152576) (lf 106115288703145) (lf 106115288703145)) (node (lf 12691900403601495457864) (lf 9371909869724328706120) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 134706416615604) (lf 107762206408726) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 417827) (lf 92369916461096) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 92367298560028) (lf 175926223028284) (lf 175926223028284)) (node (lf 942181) (lf 882790748511567884) (lf 942181) (lf 942181)) (lf 115457101795695841518534718))) (node (node (node (lf 2617434119) (lf 3522871) (lf 2617434119) (lf 2617434119)) (node (lf 1417261) (lf 783705508053106704) (lf 1417261) (lf 1417261)) (node (lf 5302231115) (lf 774711502937882664) (lf 5302231115) (lf 5302231115)) (node (lf 128108474212521) (lf 16375832692) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 25839664226315) (lf 3178861) (lf 25839664226315) (lf 25839664226315)) (node (lf 134702322458773) (lf 112161729380396) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 810743598491795502) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144046262788374758) (lf 7305793433487435923464) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 47830836371475) (lf 12080930868) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564843) (lf 131955086458956) (lf 1564843) (lf 1564843)) (node (lf 1827037) (lf 8322482254) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 130852890460196) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 125906229502117) (lf 107214061633582) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1080963973643681820) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 882790749048438804) (lf 1597603) (lf 1597603)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 1106053) (lf 1106053)) (node (lf 127004935774343) (lf 131954482544752) (lf 127004935774343) (lf 127004935774343)) (node (lf 56630151012359) (lf 131949717749788) (lf 56630151012359) (lf 56630151012359)) (node (lf 16443547845) (lf 1130533258909286422) (lf 16443547845) (lf 16443547845))) (node (node (lf 9740205152082650513412) (lf 3211591) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 12214255644) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 15906480269) (lf 819747499480105000) (lf 15906480269) (lf 15906480269)) (node (lf 68727060930661) (lf 1130537660042870852) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 783705509597364358) (lf 3424633) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 135802102669479) (lf 11677958190) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748119) (lf 7822320306140008218676) (lf 119311441748119) (lf 119311441748119)) (node (lf 1990771) (lf 9076626823570268815372) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 1597536) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 14362312790) (lf 12953559221) (lf 12953559221)) (node (lf 8389369941) (lf 138001057775643) (lf 8389369941) (lf 8389369941)) (node (lf 66528440295513) (lf 134153707094086) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1409359877) (lf 3490077) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 131951059927056) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 783713203023888414) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 16845684774) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3178841) (lf 13624270987) (lf 13624270987)) (node (lf 7717937171) (lf 100066161770526) (lf 7717937171) (lf 7717937171)) (node (lf 16174915729) (lf 963862685677174824) (lf 16174915729) (lf 16174915729)) (node (lf 130307497500845) (lf 1130533264412213352) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 31339772813353) (lf 12214452278) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 954863184882860086) (lf 1777753) (lf 1777753)) (node (lf 68727329415253) (lf 135249460641806) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 14966579351) (lf 107212987547678) (lf 14966579351) (lf 14966579351)) (node (lf 12953575583) (lf 86866653331484) (lf 12953575583) (lf 12953575583)) (node (lf 6375989279) (lf 1130534357481406472) (lf 6375989279) (lf 6375989279)) (node (lf 2056435) (lf 8707755023276515573828) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 6420223621556246741008) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 1144001175227056158) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 13154607172) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112709673787531) (lf 3162467) (lf 112709673787531) (lf 112709673787531)) (node (lf 93091568025198314593337380) (lf 112161460944936) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 94566322126892) (lf 1744981) (lf 1744981)) (node (lf 69826438291535) (lf 7969732104954111623176) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10182981046450943836164) (lf 1144021517400522768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516157) (lf 13422411848) (lf 516157) (lf 516157)) (node (lf 14564376788) (lf 1144024264971583560) (lf 14564376788) (lf 14564376788)) (node (lf 134705476960436) (lf 129752439291926) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 1466531) (lf 878297596391964716) (lf 1466531) (lf 1466531)) (node (lf 1581247) (lf 94566321848348) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 1044920335097200652) (lf 1990885) (lf 1990885)) (lf 17114734785))) (node (node (node (lf 10134560903) (lf 3391803) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059428) (lf 819734305340571664) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 7379481348182792060968) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 1130511270958104632) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 9002839869819446395028) (lf 11543511084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8117540287063797563540) (lf 7896026214343152943150) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 9002893888271801679880) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 47832447049751) (lf 12885426211) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466523) (lf 14227767374) (lf 1466523) (lf 1466523)) (node (lf 1810587) (lf 9371909876321398472788) (lf 1810587) (lf 1810587)) (node (lf 140204310421719) (lf 7969822192339821985828) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 8412490009117514285188) (lf 98966986260532) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 112156629106716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1130531059751780372) (lf 7852597349) (lf 7852597349)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 1597573) (lf 1597573)) (node (lf 6715398561535624495238) (lf 92368640737296) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 98531217821735768159698950) (lf 139646433460252) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 1130538756467507222) (lf 1892455) (lf 1892455))) (node (node (lf 110512261111943) (lf 3457357) (lf 110512261111943) (lf 110512261111943)) (node (lf 96218744414351) (lf 639004) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 900812290893873192) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792429645) (lf 1044943975603830854) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 135801968418967) (lf 112162266251316) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441649815) (lf 98964100202548) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986896979) (lf 9076897039547911536652) (lf 7986896979) (lf 7986896979))) (node (node (lf 1269907) (lf 1597560) (lf 1269907) (lf 1269907)) (node (lf 4362592311) (lf 1015904) (lf 4362592311) (lf 4362592311)) (node (lf 8389369885) (lf 1130484879457419272) (lf 8389369885) (lf 8389369885)) (node (lf 66528306077753) (lf 135254426697816) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 3440927) (lf 2483134469) (lf 2483134469)) (node (lf 101716168335525) (lf 756683904920027152) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 7822230222052832739358) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911047) (lf 1130512369261789222) (lf 16040911047) (lf 16040911047))) (node (node (lf 42332338626571) (lf 3359067) (lf 42332338626571) (lf 42332338626571)) (node (lf 16308936883) (lf 10603839518) (lf 16308936883) (lf 16308936883)) (node (lf 16107798672) (lf 92367299018792) (lf 16107798672) (lf 16107798672)) (node (lf 1080994218401956012) (lf 1130538761970434152) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5570224147) (lf 756694357259911184) (lf 5570224147) (lf 5570224147)) (node (lf 35737953542185) (lf 12214829110) (lf 35737953542185) (lf 35737953542185)) (node (lf 66526963769431) (lf 1144014369366966326) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306044981) (lf 90169885884436) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12953313425) (lf 819747502097350696) (lf 12953313425) (lf 12953313425)) (node (lf 17114325175) (lf 86869740339228) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 698139315498287116) (lf 17114587295) (lf 17114587295)) (node (lf 14020088513050675216444) (lf 9002983993249698086980) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1105927) (lf 3359023) (lf 1105927) (lf 1105927)) (node (lf 1400875) (lf 756683910288834576) (lf 1400875) (lf 1400875)) (node (lf 128107668906181) (lf 1080950779504492574) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807456308923179341512744) (lf 14496784472) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552868493) (lf 3309923) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 11275272232) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327403610133) (lf 1080958476085887020) (lf 64327403610133) (lf 64327403610133)) (node (lf 110620845065368920025317422) (lf 7969741112153366380552) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 98966046916740) (lf 11275624488) (lf 98966046916740) (lf 98966046916740)) (node (lf 417835) (lf 131954818023496) (lf 417835) (lf 417835)) (node (lf 761939) (lf 112158508318796) (lf 761939) (lf 761939)) (node (lf 69827109511271) (lf 91270471270436) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 88255274414891845003001860) (lf 94568939372588) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 95663954444316) (lf 565315) (lf 565315)) (node (lf 1990887) (lf 16845488142) (lf 1990887) (lf 1990887)) (lf 17047617728))) (node (node (node (lf 11208351879) (lf 3375425) (lf 11208351879) (lf 11208351879)) (node (lf 130303739076749) (lf 1143993478645661712) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 783718702461075496) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 1130533261190987832) (lf 7449976939) (lf 7449976939))) (node (node (lf 43433863667727) (lf 3457393) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424767508531) (lf 139649520484396) (lf 65424767508531) (lf 65424767508531)) (node (lf 9003002018649834291348) (lf 918829989817319470) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 202317723713644) (lf 9002902895471056437256) (lf 202317723713644) (lf 202317723713644))) (node (node (lf 118208171532435) (lf 13423370312) (lf 118208171532435) (lf 118208171532435)) (node (lf 2056347) (lf 983118) (lf 2056347) (lf 2056347)) (node (lf 1826971) (lf 1144030862041350228) (lf 1826971) (lf 1826971)) (node (lf 140204310323383) (lf 101166210285606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 30239724216359) (lf 109959216431139) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 116553870327836) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 1130493676490096662) (lf 7315693637) (lf 7315693637)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575462789314) (lf 8855193846986918133790) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1130504672546062372) (lf 7047274535) (lf 7047274535))) (node (node (lf 756683911430455428) (lf 3162451) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 855780147877691534) (lf 16107044892) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 52232104501263) (lf 918826689403387944) (lf 52232104501263) (lf 52232104501263)) (node (lf 110016382146554406048989228) (lf 1130538759688732742) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731956877) (lf 3473789) (lf 9731956877) (lf 9731956877)) (node (lf 7010591510958326464662) (lf 12080382004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976533143) (lf 98964368785460) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443662515) (lf 91268994875406) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164998020038606868) (lf 1597564) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 139654083887216) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 10402988040) (lf 6510338135) (lf 6510338135)) (node (lf 13872496543863466033208) (lf 8707746009480191049784) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 4630814725) (lf 3195173) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160359) (lf 79171279880208) (lf 128105521160359) (lf 128105521160359)) (node (lf 13490512069) (lf 819741998834958366) (lf 13490512069) (lf 13490512069)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3318163) (lf 24740957921293) (lf 24740957921293)) (node (lf 8929043885775664726162) (lf 131951999451166) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839151123) (lf 7822203208151649861676) (lf 5839151123) (lf 5839151123)) (node (lf 62129856897103) (lf 1108016360619688046) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 900809545336029200) (lf 12013723795) (lf 12013723795)) (node (lf 11511308765289750364200) (lf 12885540928) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 66526426865737) (lf 954873080219074632) (lf 66526426865737) (lf 66526426865737)) (node (lf 112434528969722038816768052) (lf 9003056024455457079316) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1573008) (lf 918826693899681832) (lf 1573008) (lf 1573008)) (node (lf 1581121) (lf 92364211552284) (lf 1581121) (lf 1581121)) (node (lf 193520556818524) (lf 747682759690207244) (lf 193520556818524) (lf 193520556818524)) (node (lf 14093884496544902529118) (lf 9002983994349209714758) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 774698308798349328) (lf 11611234443) (lf 11611234443)) (node (lf 15638012041) (lf 1144001175227432990) (lf 15638012041) (lf 15638012041)) (node (lf 132506789404873) (lf 15838961772) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401546) (lf 3228009) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025317) (lf 98967589650476) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 94566322470956) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507192058031) (lf 134149546344456) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 954862087049461892) (lf 11677319203) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1548459) (lf 13690847308) (lf 1548459) (lf 1548459)) (node (lf 1007711) (lf 116556286296142) (lf 1007711) (lf 1007711)) (node (lf 66528440279095) (lf 108862657576996) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 99517145063557) (lf 94568939749420) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 98961281417244) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1130494775867523092) (lf 1925315) (lf 1925315)) (lf 3195139))) (node (node (node (lf 13356032135) (lf 3522881) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 1080943083728535568) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15906480331) (lf 7527082322370501181480) (lf 15906480331) (lf 15906480331)) (node (lf 16040943787) (lf 1107986673805738040) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 3178869) (lf 96216999387275) (lf 96216999387275)) (node (lf 30239992635415) (lf 109962840309806) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426915254295) (lf 95665833902126) (lf 65426915254295) (lf 65426915254295)) (node (lf 16175194349) (lf 9003074032256896827400) (lf 16175194349) (lf 16175194349))) (node (node (lf 118209782210711) (lf 1597518) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575901) (lf 14227865684) (lf 4362575901) (lf 4362575901)) (node (lf 2056395) (lf 131949717749856) (lf 2056395) (lf 2056395)) (node (lf 1144050111280365750) (lf 7969822193439333613606) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88859811084653856798556166) (lf 131954482479182) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670172896167502018) (lf 116556554731548) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 16845553686) (lf 6778560549) (lf 6778560549)) (lf 3211529))))))
set_option maxRecDepth 524288 in
private def p30485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e6c3c78f8882bf0eec3e6413b8c0e08ec337411383960c3411f821c810f17cc0ea408587c240f2004c05b00be10847a4842100b601747a1842100b6017402f805900ae00240438f1b20b23d448318445053a3d347a580852081021e004863f03960f842108087022e016c02e805f00b2015c78d90591ea2418c2138445087e0a7427c8f4b1e8e410410d8113021e41bc0d9801100423cd40af830f068604ec293415f8842016c0438f4b09f241bc79a80591e36015c08b829d021e02b40108011022606cc0d8808304aa3d2c27c8dff1bfa0a6c18a877906f21bac17186ff02be3d3c2678477204d0a6e1918527056604ee261815e801318fc0e583e10842016c02e805f00ae41648318427088a10fc7a684f91e963d1c09d904104360024042c79b0f1e3d141878f548013108402d8087010a3d340048f3510863d0411b881c8277108402d80591e3602140438297053604ec3cd878f1e8a3d5418783d31e5904ee30c8dff1bfa072c811800b108641bc23b84d31e823cd47a78f53009e0b9c30481f103e6081413a8379027640ba210c42100be01648418f24a1130c7483a45c78eda171c32c5073835a061478fc02102191086210805d00b2420c78f400b801600048395087822e06ea842c2bb06f13c8e159832091670e041e347e7804206122a3c7e71166151a78cc13903111f363d687cc8843045c02c80572106375c6ea8f1908423c8a78cc059210618fc042808707c2015c78c486b91e221aa841c11720e306b40dd490387c241c228fc3df0392014c014451b8986160a210c43f07c241a421085cb0baa147c28d89030b0611f423880110801240e24384b490c3097413c4007800e0004430481b922a206a476c91311d91fae3f58902a10341e446e507f8c26014c200507d917e222283dc1ad03060084085506f89aa001c000906e90c305444308546a0f3245441f5077835a044283ac71d0f0541c628b84450841418e223905d8c6241a281ec517088a1092797c4d516a13cb61f38085010e016c02e805f00b2020c02b8f2d1e923d0c78d9059053a111422390631ea23d2c7a680091e6a207411b8f4110861e541a482e11ea5207602d8f4d01063d1412a9071009e133c2698f5305ce05820a7c13b06f100262f8800b0012001c00084d520e20fbc7a28887111208dc3f387eb1e822074420814f017e0752796c085010e045c02e805f00b2015c4958f251e3e0f8431f8f19a0d2109c2908f2f001600240008445088e3c9c79485f10c3641743c780c30cb223743f0883f110a07541f78f1d099e13542698f191e5a04e402782e702b924ae0d6892a908718642f88009000240f432c80c311ca07543f7c7ef1085207e3f7881e816306640585071801600042f886190f3641c2839c5f120e3196481083eea0df151c81388b1122a030440d814ea0db23c4459502f8e3e0afa419d02f106541ae1f08420a0d30f8421150599e920f8482c50678c7e0a82831c1cb20c5415e1f09056a0cb076c0145063843a18cc31f8462a09b413441950618d760a9282fc7f510711fee3fd88328f671e9c3d9492b821a00840c1489d9256227282ec78f0c36408a82dc7ad043e18e431e87cca0b33d247a190578c7e108a82ac63d0439414e0e5821ea0a304fc0c1504f8272060a826c9271181412e12e82a4a0931664277504787c2109a822c5891545410e81885bea083072c31f821ea07f130c27a503d8c32408a44dc927113540ee478881c91d7242447550258e3a1d12430d02510351fe63fc8860a073245444250378c7e0872455c927115540d63fb88c28feb1fd444e47fb8ff640ce46085bea0633f74461502f924e245a816c7f3115940ae44488bf108140a61c88ffca04f002c00083eb0a8e2214812c9151161408e00580010be20fb432c9021910a245446e501f832a0664086501d8e6a0e1c3db501b8c9a074c7b1501990be244448e501784ba0a8280ac25d0d5e077413d46758b961dfa339c6730b9619d2809c5d70bba1b9a808c5cb0b9a1b9a807cfcb1241403605986831ff9402e31a877ea01305541fe84f6a00f3fcc349891f0dee23de3fa88f69fe70e247f95005924a245a801cfdd109d40063d485ad0d861efa427c385109d3ffe0e681cf06f13ff612e827e9ff7193437c4fe98f4e3fa2427c7a70b2e1cd43db48298fea204c08d481590f21fde48d8828878723d41e147dd8fee205212dc7dd109e096a7fcc1d9072609e24a0c3e307ca160a49fc941127e00a27fbc533097613727fac1450e5213c27f9c5970d261ee27f8c2b31fdf09741c983789fdb06442cb819e91eb3f7443c48f38f4e0e2c34986f711e623d43fd87f1113624643dc8fd18aaa3f427f5c2ad06153fa62cb87b69fcf183c20146ed92262112375c6eb0baa1bb27ebc0ed1fad04460888019022524be4978fe5878621fe3fc887e919f1f7446785c89fc73f843e2492b91f224aa7f0c92b10b323e442c4857924e215a7efc6f70f7223d47eec91b12313f5e3d48fd69fb721dc7ecc92710653f5e2d781930d860ea43e281a91fab24b441dc8cb1075249649389249fa702cc13f4fd18ab2129a7e7c39304f53f362d085a518953f2e3fb882e9f93064405f81a11023046c414891b10210f2e2d085be87930f2c1a783c88b8706442c5837f033d17062e185550b813f1e34083730b05) (ReplayFast.packedGroup 6 0x437a193c44d07c2145419350f38c1643ca7f8c3b31fe120be4178359119621c28b3c13922cd45a6038823d2215213643a884ca22708ac8895167863a06221f6c03901860fb2412c7110a120c144125165813e458e008810ea2a318d48a85059a0b2195a849c6790bd122b601e8f472042438a434c22b10d120960b8876d21262092286c565115a14328b0c22b0f2218a48afd0590cb141560e5831d20a941ce037812120e545760e5830f0c7a0862885c1cb2215456e46188a5923622928acc60f204a133c85882c102a1438e1eb85f121c5455e019808e878320541e0503787b240da8aac63d061e41d22e3c61b0b8d0fbe1eb83eea2a7070c10051138386187c88950f7838644bc14590f6a2a31f243be514f8232023210fc07b03960c7410f48e58c1240922e3c8e5121a171a8a6c5ef0f2a42f28a4c1cb2291452e017808ea06f13f420a48bb83960c3c81b48ad915a244445d5149861a40da8a3c4cf0a9d442e31e910aa28b19e43e486e6a07b0f8431f903ca2870f4c3ec51418cf21ac289fc84d0b9221d446c50d380fa434a89ec3e100fa148421250c980ce432240ec5a3103944ee29d8b82a2731c0433548e9922a23a289bc5fb09b21cfa405c9131015431e02f8131218d44d60108114a18f0c1428490c721f12416426873f10ea2412899c1ad030921b6493886d06b144c638e877ca25f188c2508412a25b072c81b44f78086027a279c4f30ad213da458c06b1161100e1ef8402a25719b42e686e8a25318bc33651278af215cc29151258082049c04f51238b9e1df2890c041024e0282889c2f9040143ce1ef804d222522c648490f30c53070c3144885910a135448a88b10a91447e33b869ea23b04c40b850d38c620f8422590d2a23706b408651198bb2176c014511787b20c1486d90f921e743cc4495115910a24543ff808ea227124c2005111850a043a887c04901b9443648a888521d10c6e02f8908862b0c5418d8378a12721d448648d1922a23442e448898c020884881421d839608723f5c7eb1111241e48989068c5318a484940938cf21ad2048c0910002024a885c30f043944261eb803307dd441e33c86e8a20b1c1c33551038e0e19b2880c26506f141be8378884a1ff00cc87450fd838618a41828200a1f3070c3158200822718cc089484583860be410090f9108943ee1ec81c30c56080420a82f509f21e0a87cc9130ffa024287bc89321e607fa87ac04901c524261ec862709f61052434c2f90f2e0b244348908959b094456650f3917e212a878c5ed0cb143be31a87870bba1bba876c6591f12236a875c6b30bba1d12874c3d70bf6134c1f7452b835a061a294c5290ae214aa873c07f20ad43962618526a1c713541f744598c1e139422c4fe787be3f9a870c0492135437e1828908a1bb13f45a950db8c4e142420a50d9a17a017c86bc8e321ab023c401c8bf1005432e03780a2864f18ec0398424864b0c941b283269e9307047a449098386432a406c9091019434e28b8424a1a3004c0078182a19f003c0c250cd838608a40ff9083011d432e30f80670401107e1f0841ea193070c09882f90402431e0b88849104723c4411442380f2108a179c1df02aa0bbe179835d05dd43160c987a90b460ea43e18fd5034d40de03f90368317114c302866a830f062c00d8186a187072402581ea8e9f0e6c2d28f248e9304e40ab46b98e9e173c3a446b78d72173435b50c18f4e164c0618f350d3609c485fc91f10a723e442950bd8c3a196285dc259052142e630981f2a16f0c74188824ca16b02ac06d50b38e3a1d1a858c71d0c1e1d1a857c3b3063d42b62f280289fc704e40c241d585221ea47f14037838200dc13581d4a15704e40ae50a98156042a853c7ad0fa91e1638e874a8f031e042eb8784921f0d644878916a14b072c10fc63d043d428e1d6904a90e70d644408872a143132c2da852290cb2444432509f8c6a1f243bf509d8efe1df418e8524a13702ac06e50998332037284bc4c50e4d240648a8900853702ac08641b183620a6a84ac1cd04be00a2817c05f205d424e17d82009f8b00742f44fa98c56104e1ec84129f4f3ea43cb87951f4d3ea67d4879b1f8942461ec806b0829423e15983789f471e343c58fa2a11b0d841b98278a117072c31c85e8a1071bb43fe4a6da10629b43998a6aa1071cd439c8a78907f023441f906f922a1ffa82cc6ed11b540be1ec8413205b0234446c88d12261ff278fc01b1e3d409e12e829ea04739f41628df0914f24444534fdf8f4e3f7a22cc3df08b2011c20147218bd21ebc3908582923318b4336490f924e21b23f8c9190fe2230c2de479f923a1e7c3f9c7f3121d3e6e1eb83ec9f13244c4464f53838207523dac7a70f693d4603780a09e9b18b43354f49858a17cc01d81d69e8f17c421b865890d30cfc422891310d102b612e80ad0215038e09c815881bf037c00880e29e4b3c942de4f4583260e9407b81a891670e644594f438f521d643df4f3587161a6c3dc4f2d8b7e3c961e38f1b9192232c43e48438a1a40b441b4161832216f426b819e82b7056c0098160814f0724022861105be090c0f840a5814e003c05247e18ffe1f7e00687e10fbd109e03e8426903b16fc3e286eb924a2302213c3e10a4218ec21344218a42422214dcf911f0a1e4c7cd41b183623e0c3c88f968363)) (q (ReplayFast.packedGroup 6 0x225c23d41eb809e07aa90dc1630ea20c8a90cc205053d485e30381eca42b01f4835488d80ba10cc315808f111a1052909ca27143603dc50a4fb98c0618147dc5211807e17f481590e8a33f18ac0ff513580ee467a0c6c1ad00ea44d40c6513380ea44ca8fbc8411006463e8fb808ea29b180c316918ea22b01e48b650e3a22a43a2837c02f229641bc87147f589b245322b2d03900ba070c01985f10fbe0fbc7cd846b0b1a129c3fa8564a41f184c22888fca0b701dc82d520d8c3e1e6c7a351b7805e10e48db51f38c2647ca905c7030315482611d81f0a40f0de438f82bea40b184c02991aea407086c7f8821ca40301ec186821ca3c7478c42051ff809e184417381f0880b184c0298404a3fb1114834514f805a01648a751fb82720b740ae51f9846e45228fbc009012147d616f81f0a3e7014c20151f18516468a8f7c43f11f947b616e8156a3d317c48f4511b80ea446a8f5c60508a623f27f3c0511fcd23f602688fca3d30fbc7cd858d097611ec44b8564a237049488d51e7823e42d28f2c2dd03e117f616385fca3c7200c04451e18bfe3e6a8efc63123a94766312802d023247622fec5fd03ad4776229866e8d0311b434051db85660c8a8d8c4d5236147661459083811a420c0ff51d788b619ca8eac4470845474e31f821aa3a300b408c8059225e473e446808aa2c7458c05051cd88ba472e09680a4900f1f6c40380caa393048405251c78e1a19ca8e2c03d058a075a87bc51721ed420601f842d03ae420485e51c38b9641a28e0c045014546fe2e581eea37b0e4c7fe51bb80e2028a8dcc03f0bfe46dc162888b0fde075a8dbc4d507dd44e63169138a36b011405051b3808a09f28d8c5ff1ea640ac1f751af843a086c0f88ff103dd46b630981f0a357184c0f751a9a06e13f48d3c54711214696022809ea347187c11681fea3430174116914aa1831f2486043eb807a0faa888c62b00d61bb488881fea33f0a748cec63920a5416e14e905aa3370ed419151998582056a81bc069206d422631e9088a32f16f443888c2a32b0acc17451938c7a086a8c8c2650bd1463e380866c89d713ac202518da042194a8c5c1a30379462631686010df619b21f5c4d507d544a63019128a30f0edc1bc518580de027a889c0672225460e17084ec910b2214440518187a606fa8bfc537145545f678c8f36a2f30db485751718e3a45428b3c153028545862f787970cb145362fd83ee8fc73d8427f8f6a81f71f8c07d513185660baa83dc62f2261203683d8f5a8fc720343f1465d848219ba32dc65d0b8a196a88bc0a90fbd43ee46d86529fcf13ac7f350f780e641aa86ec5b70369389623780b09c47388c7128582a1b743342f8803d11ba40e41f750d98a6e2d4a866c5f10cad43068099150a13b0bd43c3507b9ec608ac7ab505b8c72086a81dc2f5030d407681d800c884b18fc21250098c621092803c06b21f505862c581609fe718f484e4fc980ba43327e3c43521b1211611488449f471e9c8034f4387123f221f6c3d707d93cd630f91609257188c87b49278866437248dc38b2181245603a907a922701d449549118396416a485c7b11f8d23f61ef917891f701ec8b348f988624532478c06b222d23661ec90da91af1e247d140878382021a46ac7a71e69234e2d48f4291971664804419f8322067a0d4c19303511eee3d387ba83af07040eb41a1832206820cdc191033506760c8819c87d30f5c1f443eb87ae0faa1f8c3d707e106ae0c981aa834f064c0d341a583260692101c1c3040510561ec841483ff070c0ff41fd838607f23e0c7a90f811f1e3d487c68f871ea43e147bf8f521efa464c7a71fe522fe3d3901c8f6f1e9c3db441787b2105a3dcc7a70f711f163d487c4910310dc8b848679102219a418c8811061205e44088169133232c4644875919622623f6c8750fd9201643a880490bb22fc42e47e9917e1fa2449c8bf1125225e47c8896902723e4409485f9222217a438c91b10e11f9648d87e49173249c45c489f924e227a431c92710c50ac647882b0917b23c44854809922a2022437c91310dd1f6e48987da8e3723f438d48b991f61c6a2e4c8d90b9122de46b85c8914723542e448a191a617222b2c8bd0ac9227e45b856490e322e42b244c191461302437c89f0981217645084c086b321c41ac47e590de0d62158c85d056100363f2800c8fc71f8c00647db8fb600323f4c7e900191fb63f6800ca1d7182487545dd8bba1aca897c065225d45ee0379124a1f301ac87c431b88660c6a211c3e1084542e60e490b8a12f1ebc84b40378bf200da7d4c06b1f513d162d78f449e9308c47a4490380fa240a042c07d010904ee319813a8287065c0a147278f5e1c9a10dc1cb043508660e5821888e30f8c23841f3839207ca0f8c1c903e107b60e481ec83df07240f742178396085a202c3df08091a063d88680884b0f8421242bf839e0afa0f5c1c903d506d60ca81b49fd30e347f4440187be10021ffc3df07fd415603d9054a27b18ec89e411380f6044a820c07f208141fe1ef907ea2f3122c20050ed86da0d9c19044118c3a0f648768410a2ef048483b48ad886e22b28afc31120e9080630f81c322be0802141c2d906f109f613e835f050545d63798652a1c710dc871517380e641a28b8c03d21c545be039916d8c6e41a28b5c61b22be) (ReplayFast.packedGroup 6 0x398c71682a11ca639ac02e90c71bfa19c427c90d105ea43e44258893082e12844d6470f8332065408b811902163752381c2fb18f519c60cb81950309188e0238d9f0056395c22986230c6618c43178e2d1ca639ac27d888c8c47180488245818aee15f4110822f044a392c716910b022618cc10e8e6b1bfa0bd402d85811cae149c27f911d1046224418d8e53088240222c0c4570ce100de1b9836104fe1c0c72f8dc113a6393c02980471c32367c8fb8037044208cc1128e5b1c5a181422b86330ce100de1b0837304fe1c0c72f8dc113a6393c8fb8053008e00ac2c08e5b1c3200dc42088031b3e114431180891ca610d481e4089810a108c04446239cb6386401b907911ba20f4376826b0bf2367c2bb83690c2e188c21a8e5322da18fc31d8e631c5a093c73587cd0de601748a98c6b0eb61952311ce19207a367a2c0c0531c32397c6e080371082200c41e86ed00a237840238d9f0056005400b819521a6160472986330c5e38b473590f9218e0bd48688dfc8b03181470c8e5f006e2104401883d0bf207048698e5324160f6472f85810aee15bc2be890b1cc617a433b86230e1d434e86991df011337f46ea8119011147de0238d9f1cae47dc2148433087a4b728fbc0471b3e395c0298e1904d600ac2bb857d207a0884119822f044a396c7258e2d2216044c7358527259e37f281ed1f7006d274e6e08e5f0e0616042b7857d07ce17dc23b849713a609ac70c804f1bc240f472b84ef09aa2d8281ec0451b3e00ac81e8429087610bc96ed2dd1cb540f67cd888b100a2a5405f808b00be017402d8e531c5a40f46fe49d38ade16041f384971b82397c1b0837304fe274a96ed05d1ca545b6222916c8113016c04452db832a04b40dd52d58332065414e8114a59f13fc576470f8e1e233a8eec117021927d618690d093af169495749d58332065496849d388ee2b9a4d4c51506451c0e4d48702939b06640ca81148e071c0c1b0837304fe16040cb83690ade06640ca8e5f1b82398c70c89d304d6125c1ef802903960a8471689cd051626b608a8dd48e070d841b9827f0b02065c2b78199032a397c6e089a91c3209ac4e9849707be00a40e585db135a38b4381822125aa00dc729883d0c5601ac37681ff050a04544eb80f71ba91c0e0e58e2d0bb6174c4d982271cb61c0c8ee49d39c3209ac0cb819913a611dc72783df0052072c2e98e2d080211542298d9f049e08944d949a99b82397c1b0837304fe16040cb856f0332072428f92d90052125c727822107c211dc2fb80391ca627544d480bf12864b6c4fa8f9b013a222c6cf8805259d4b6e216842f1cb6091c6cf52d9832e066496c50838332065408a901f050a045c84152d983de07242e88028a5af0e6c1e249d3832e06644e989d500514b5683484430882093a969c09d049d4b46091810aa59f017c04649cf93a212c44ed49cd832e06644e789cd0051469e27d91a7121121ee1038209208d219606481a08d531a8c35485e8860f0e5c18383c510ca21ea33ec7b10cfa160a966c1cd03960a7a965c17702fa00a2964c5a30f5206442c58870a58f14a429684c30aa54b1613182a4a587168c91286eb0b79075612c80ef03a94b06318904683ab0e9c36a81d4a57f162c95552258746489295ec58b25564aee81a85bca573168495bc58b25564ad681a85bea56706a482685c0a563046c40bc81711994abe0d492ada09a16f2955c389017e0682049c6ff01254aa610282a2a4c3082c19241ab875206aa1adc35f06b6081c93042a780f214b2151c2a706ce0a8a46ac5870fe22352953c4bb113d4a961028324a5470814950d0ed05414a4e39a838b0d261ed448e891f10be214c9494d418e6a1ce46a0529f8c7a086294ec589117d4a6e12c891aa533132c0a1485190ae21423e3c5b107521dac3e3529780ee085a94ac3a90b621f12927c145249d41862c987b8a0330c3403d904e8f3f1e7c7f447c782de1f1c0d5cfd50355216e07290608523216c14841ed8c1a07b242dc83b10b50b3e80c82cea44f2494913529383a609bc948c357059d4a3e10282a0a51b161429e85b8a44b168c912528b84b209c2944c59311a94a1e10890aea50b1fa445b52838d561a942f4525b8b52496a940c39d0f8549762d6925ca4ff248c917527d870e1cec3db527581a649d293dc25d07760a9293cc5af0752497293bc6c50f8949d60668028a4e719347c248a987861eda3fcc7f9115149c63a88163064949be105831ea4db16c4913487591ea1ee223cc87508f148f61568837870e48f43db430b874216ac0b7876103560c2c4328836a4d718e410c526980ee0a92933c9250f8949961128f7aa4c70844930c103053d497e41888a8a4bb1b0c3e2525b8eb21f0a92cc5af01ee06aa92bc2790c1a07c292ac38d0b2e1a0c3dc525383b20baa928c4c30a49493e39482eca49b119c253524b80ee00a2924d05f094d42fe34988c9217e09ba923c5370b8149161d487c324873f540d452418b5a119c91b523f8daa1f1291ed01905a148ee49492399fba22fa91bc7c5113a129a91ac36d04f548ce2c787330f6d48c62d69226a45f1ccc7f4522da00a1eda915c3ad054913862708582a4531dac3e15227874648963ad87c2a4470ab44365221820a0a9290fc63b22e521d643a8920a43b18440f64897923a1fcc3d1447b923e))) (q (q (ReplayFast.packedGroup 6 0x13543c784ff0a8d0fde1fb8e530c7e396c4d6802b1bfa14bc2bb857d1b3e10f42e28e4f0c46149c8234623a216088411b918f1c321ffc81c907921d20fbc0eb8e67099e0b0430487848b8b016c21e89ad0056014c0288e191bc208cc098914b0ffe200c40d907911c6075c1658e6707fe456473543ff8c361e3c32c43f7805637f42978e5b0aee15f4203861d086213f481b80690a4a223c44a9039100a0fb46cf89271536022c23183f701822d8a1f6c0470086393c4408de08113005c72d862301120fb47298671044208d421a822d1c9638b48858e6b00be00ac0ca89bb13ea37f48e788d887db022472b80171cb60ffc1f68d9e87ff02243118e57002e396c022844d1c32089c82b8e2c87db08b4716863f23f9022600b8e5b0c4626b41f6802b1cae370401b837306c2171421492db1b3e10ec21a8e4f1ca6014c24482791c320ffc38781d71082200c04485d50e161ad22e2d2db002e396c31189ad07da00ac72b80371b3e17144df89370e96392a4dfc9bb011926b62f885f31c9e014c70c474b8ffe41e481c802b137e39ac4e889d31c9e26b40278de10fea399c38e82df0e9526b60158e19135a01524e9c02b00a6014470c8de103ae0b0416587851ccd274683c90390056133c1f78e4f00a6386438781d6937f200c47187ff207200ac30d86570cb21bc43c48e67137e133c27283ef1c9d26fe1b9836121d61ae449fc1e504f124de40188e30ffe41e481c802b0fde393c2f883ef099e24fc32c89370f2239aa49fc6190c3a398c8b68e52926f45844728e668fdf014c0288e191e9237822e2c05f00ba016c7298e2d1bfa18fc04243ed8c4600ac72b80171cb6370401b837306c206542f585cb0c1618343048e4f04f238647338937127e367c02a843b07da133c1f7888b100a1fbc2fe8e4b1376023402e805b0b8926ee0ca9086934f017c02e805b1ca638b48a48dfc87db396c6cf843b1c32269c1f68841135b46640eb43ed900641f47cd83ed011a017c02d8e53010a37f21f6c3ed01822eea4d3cd9f1c32065412a824f2032056c6fe82c1068e016c0eb88411006023408b81b8927f399c70c8e4f06c215bc1b7857d0086378427a82f109b20b2c6408be1198a026405f8a6a926f38647278e6706c215bc1b7857d0466367c0218de109ea0bc426c82cb1635188e72b8197033224dc01485d10332065c72b893700520f8472980171cb600dc4858e4f085a4b6c6cf805f0be2370401c856f0afa188c26783ef111620144d38221046a08cc49f8e4b1c3247d427a49a7833206548a7808d23ba375249fc221046a08cc72591e51c31188e72b80171cb600dc4858e4f0332065c49b802907c2394c96d8d9f127e09246e085770afa1d147338623044208d41168e4b1c5a442c9008e6b1bfa14b43c485091411188e1f08e53085a4b6c6cf8039134e378431187f4934f065c0ac4937806e242c72780171cb637041b98361039209e449b843b0ce124de72d81c91c32072c716822725b6093c4dd89b3134602fc0648937095a26fa49fc1970332178c856490b8c161144458c48908011c3e27384e51bc20b2c733441787a606f200bcdc10332065c00b841700520f7c727803907c2394c2ef85e3049200dc300837306c21c2422b8e5708561c3c13c8e190d6a17fc2398f9b1106222c3768f89100a242c6cf831b116239ac725866d044208fc8038e2c9217065c0cc845f134e274405f812d127d22c602f822f011d1c3e1f08e5307be393c72b842b0072178c335845f1b3e017c3368221048a08ec7258e2d0cde22c43fe8e6b0dda3e24803466f8452023a20bc03703920d841b982790bc218041f5c7070d6509260cb81992231005e01b8dc106e60da401584171c9e005c11082491b3e0fac72b84390b0218b431986310c5e38b41508e531cd6017438791cf06351606300910287d7005c01b82210e12475a124c0170442105c01b82491cae118438486728493393c0218de10ade15f429784d509de14bc30085770afa1c2422f866f0c6218bc7298e6b0a4610ac27d8d3c802f105c727802b006e18041b983610b02395c1f586fb0cf218b400b8d9f008a010c13c8e191bc21ad42ff84d508e60fc422f888b0cde1fbc12491c51c95005e1f5862d006e180400a80170cf217a42c08e57082e393c0158dc10872418c729918f0cbb017c21c87ff0ffa40e47c490ff1212399c38e8e6a8c47222c402918e8b8b37f480c8e2c87d7105c72785811cae19746cf8439005600dc6e0837306c21c241f5804f04f238642ff918f0ffe40e47cd84730d6d0fae01b8709082e393c2c08e570cba367c21c8e63005618046e0837306d215bc2be8de100aa13bc26a918f0ffe40e48db83eb0b8a11cc48582450476076c7258e2d05421ad47e486230baa0a2c72991d51ba9242e5e08c930182111c52a8e53024a47446ea465d8b02395c20b8e4f006e18046e0837306c215bc2be8045008609e46f084ef09aa1c2422f890b0c661972485ce6306e60da471682a113aa37541458c71197e2f5404c80bf14c9160620b8e4f1b820dcc1b485810c5a18cc3188e631c5a0a8472986230ce34b6c6cf462380d606640ca842f23b226b22c0c03708af1804384845b0cd5105e01b860100a6011c0288e191b3e37842c0862308ae44146f08d9f06e60da40cc81950c2e18b431986310c5e) (ReplayFast.packedGroup 6 0x26ec03a8e11108a105c73c40898c4a299404080931cbe19e400b807500ee189402b89bb011602740448dc91c6a3814016808d0ffa1bb48d190df050a3b0c74e4089811626ec00b80570c4a020403b80751cbe19e4049809d001e032c0448ec302061d2a065c61d01ca022c0ca802d011a40bc3ff87fd0dda3e240658df923460a144e940cb8c3a10542d383d91cbe19e435d808b031e236481b85030196468c87c828502d23b0c6c88eab0aca242c74840cb8d76397c1f691451c8d027674b8dcf1c76382c016862b11e2023475a87fd1b6e3b0a049c6fd1cbd02266e78dbb1b7e374421a88f08103189472980930c4a005c02b800f1376022c72d84350c3a020403d83ff005a023481787ff0ffa200c81c88091f12238c6ea801700f6397c306800f137602a425080891c2219e431c86ff0dd2081c0f78267019611cc35840898c3a015c20a84f903ea397c46c903707da022424d8ea5013a3aaa24dc1f507da003c72f890b1d163a4404ec6ff228902260fa83ed0c3a397c306800f003e022c1b7857d0be243347cd83ef0de211cc2678089013a08dc0f882df09361c9c01b8ebe89374304804408987da022c72f916101110276378809c87ff187421a808b1cbe063c6c58db51b760ffc3ff87fd20723e242098415206e126c24f8dcb12161e148f48dc687ff22546408dc4810302040e0c02d1b81020621a861d002e015c4dd808b011a1ff47c4841509f21bb40418081032a38b481d90f881f317c47cd40938c4a005c1b9836914ca394c0498285053e084403d82071cb60f644dd801700ae022c311808d0ffa202c7c4861d082a07046e98dbd1bea02a407c816702de26d43ed41c19376005c02b808b011a1ff47c4861d082a0f6440587ff038237546e08dfd01521f7c0b380f88127188c31289bb0116024c5328e531baa396c7318619094240ba049c6250c46423400b80571376022c72f86790dfe0ffc5328e5b1c9e02342f887ff20723e6c37484730b96024a312c01700fe27341b4807906e60a7c007808b1cbe24dc42586251c59212e21f85c48c4b398c311801700ae26ec312884b1006023480cce5b0876393a312c62503fe27d61458dd4939b0da400b807906e601fc14f80570116397c49b89a71cc6393c7168dd51cb6370421d91d8934f10fc33849378cf218dc37f86e8912b02348a789369113410c3dc4671891241fa045ce5f0442222433889f5112a3d3400b807f111219c44fa8221112a3d3400b80770c1a003c80c81f105be007c1b7857d1ca6375404584a11cc619e431c908b0dfe273244ace5b04663862045c889203208845328e531cb6269c119861d1c32104c7a6889513763704402802d0115406672d82351c95222680c862f1111406644483690c6615dc31687cd25b6367c80c87070fa70f4c3e950199c5a08a47254f4d80963d32804c37306d24574934910a9f9338b470c82251b3d3d4e3bc83288fd71fac89b4f4d8c1a09dc0f74f49891e4262493c1970332249a761c6350dd13aee3178e7f8e1a19b2720c793234d36de14286ed03fd34f61b983610332037406f804b04f533162178412997f065c0cc81cb00fe00a220bc195082d20fe2ff803f107e3d4a640c235012131c6214808a98d716c40d44be1809e4b625eac5ed045a195a5e0c597071a1ee2535cf451fb60f12532ce5b086a394a52ac07f23a528262cb87b893eb38b41168e5a93ab20c449187b893a7049408849d1a03a05424e6d1450e4d26fe27e888c926f065c017862323da36da49ac0450305249e2e885d3005122c6305804708aa22c2472c44322291fbe1b983690fdd206e30086fb1e991fbe15089cc8f0b00b40198dc68e9706540dd470f847e19b2311c031005a36f22e3c05f205a0c6a2a3c37306d206640ca811520ce108a1ffc60b0912024a1fbc02d231d0fb61f686390c6a391a1f6cebf0c7a39020c2c05f0829027673c91451cfd02260448ebb228a3b0a044c60911ca450475f40378cf2422a00bc0371b82005c72d8089013a392c3cd92db1b3e00b411a843d231e1ffc401903920f2238c0c283df07c2393c729861d1e8d06163cd81851c9e17c4874920d1e8e0ffc7338e2d0c2e186473586090e3a072c8498e62830b065c0cc851f0fde386401485f30396196430f8e2c830704b4050409d8112005c72d8037032e065404e818503060bd418683111c5a39ac1fb86230a8e26b43c7820107fe017446e8d9f20720fb21fbc57d0a5e15dc29183e11cd61e3c30f84f9032e06640ca870f0052072470c85f3044e08042e3805d00c621346cf8dd503fa0a14968409d8112065c0cc83f70e960f7c04e8029039638b23a5c52f032e15bc2be81991c9e1d2c6f084ef09aa26144c180288e97065c2b7857d02b2460c0ab409d802e396c0fa803701120fdc3878dc106e6065c1b0819907be147c01482791c32089c4ba895b12ae254405f824f013a24d2387c429086e1ad672785c58c1622c21fbcdfd0112005c72d8dc1006e0fdc71685c50c4710f421b8d9f008e393a2e2c5470c3e26b42978dc106e60d842b7857d0b8a39ac31186570cb21bc43ca8e670c121c74472874702aa0b7c277827907fa1ada311c02b11ba238c81c880307da463c6cf45c58f1e45aa2a3c227045a38640228d9e87ef37f472d83f7008e010c8b483ed1c9e37847358887086e)) (q (ReplayFast.packedGroup 6 0x3a5e17582ed009e07ba665c69319953a4615a80289d171b8c37283bb0f5a06542db89411cf30e4c7f78fff056e17a2148cf45074a0a424eac38b0b2e27546dd4e6b8e520bc26e7c7771b9d399e13180289cc7081c08482a29cbf0a8472782a49cb7098c1544e5787761eb43bb87711ca73ffc8c8837898830e6c1cb8c409c9f01dc10e402580b217a4012810e9c9702ac7fc4e47856e0de271dc3f90e86185271ac5cf0b961e0a6cfcd9f05e138b61bc8fff04c217a2169c39305a5388603d89109c23327c2488bc29c1702ac13f4e0586f237f612f810e9bf3236c7c4912e9beb00840c44de7891e12da6f0c06d0905376603882169bab03b42d781a885a709ec16983789ba716dc1de87cc9ba31b942f44dcf8ee217a26c8c69b1b21373613086809b970e5c1e14dc98b5606a248dc3812512246c491835310fe0f1a6e3c3b506f137160ec854705d137060b785ab034d36fe34890609b7b078412a4dbb8b2e4aaa6dbc8c90b2e403c9554db5856626d26cfc36d0501364606182709b1b0acc8cd4d8b83b20952662c39303ce097413d4cbf8db61b7c2f44c81871a42fa40ec7a910390ffe21683fe840310f41004bd588723cba532c61f17a919be02e866e8bff17fc8404885886e22124fac3a724ed070630c81c08e1f18cc38749d380be33120eac5ad03a9274619d9292939b16c492249bf845648324dac39324a526b621e91a0926f01748f848b98a8243623d5c7ab117121761ee885c90df0f7443744c187ba130238dc7ab0e350ac60e382b084b7071412d492b871216523c2c5b10f0916a61d185a889370e3424d48f180d6467a46cc6011f7122562c7927c90cb10e487f47f5807a1fd2425c519211121163039208908701a446c483f9f4e1e243c8878f1f4907fe30781fe9037014c8d5442580fe1092405c0532171202693c86eb07951fbe2c385be8fb74a4413645958b2a21923c2c3a90f851c261c685970fee3f740cf924f1fd11bfe10290ae8b5316a491446fb8b623f6449281a705fa1f0a248c59509211ad62d185bc8cbb082436f90168c4b167c2c585bc8c4737346e585828c17210c0d345c7815200d44e845c58b4a1ea42df881d11821aec7ec90a301ca06a22bec5bd0aef1bac3e14565876648622a3c36d06ba076413d44eb85420a94055924a89430e4c91a82ea893f0e04919449b8b2e0682249c0772149124606081a089070ef486e4457890612442c14417846e442a209c609006d0ffe01985f10c3a023c7e387ff0ffa40e47c483ef0a6606121f6c11f21c108fe02e91a2840317c487f8795231907fe02884ea838317b48ba41b980de3c62044c197033202220c7c5150f0105a631b86e6827741640ff41158f2a1962065c2f90401027624486b0812301d408a404da5b60132040c06b125501360268d9e80b3007c7e2404d9cbe01340408e53013a017c02c86010116066438480cb1c9e04ec22d80911cae00cc729805f0aee15f400b89bb011a171c3fe865d1cd61bb47c4862f200e19b4716820b00f614943c1413b9cbe016402680cb1c9e00cc38480811ca6027402f808b06e60da40ca816908e626ec04687ff0ffa40e47c4881b23c2398c70c912f0276375415089d282d3397c02c87090965032e22985c4813b10a421786b4809b016472f800f002e0134727809d085e10e47298e570c62115a04ec09d1ca6020602c80811cbd02760078017009237840258e19009a393c0158e5f00b21804045805f013a392c06581691c5a398c3f7892b1ba9032e31980ca813b027486a884082d319e437d80e18d62036435940cb847e160204ec5ff2389024e50e814d1425020631886010e12111c33540599cbe020402c842921e6406202cc0591cb502260e4804b0051016604080831cbe02241f08059005600cc018802f197e027404940598102022402c8e5f1c9e027630591ee80b302040458e5f0332016400780570123123c7a480e1022e099c13b809080b30164044809d0116397c1b983691c5a017430f893721060a7a04ec05901120f84040808301160dcc1b482a11c5a398c02e809d0092012c6f0824f20de395c222854713ea31ba04ece5f091e022c0cb81991e9200a407081170392099c048c83f1c31016604483e1010232fc025809100b2045c03f808306e60da40ca901f054a29548208255068a06e202cc3e1197e012c024807f25aa378408b808b1cbe123c8b680df04ce027402c906f1cad02766e991b11bb10246040808907c232fc0248de10116022404085f101221ffc81c907907de22041f08cbf009617c470c8e5703ae11140a68a92812738846f3860d1e9a09dc0f982dd04a50226040808b1cbe0664729805f0c3a024c044808d0ffe200c81c907911c6027424780e1009a01244d68e4f1bc2195c1f787f50de2133c8758e66813b022c72f826704ee021c70c408983320222049c05f1cbe066408b8093005600cc06e84931c9d024e08b8e5f1e92045c30e8d8d0166022c0c7804d009626b47278e190126037c1338087107a21047c4907d082610547cd84670b4e47a2049c48f1cbd022601580330062393c70c849304ee0382040c017010201dc7168081011218945328e5b0382187c00b807500ae003c4dd808b1cbe02343fe88030dda238c8d180931ca637f481789bf0d8e395c48590cd1c9d024e00b80570c3e) (ReplayFast.packedGroup 6 0x6d208dc11b21c10c2615990fa8237007c18487c1023630245e58c0510522fe436388f282370c243e08ccd017e302c6bf91030236226c6b286c71fa23d0a605cc0b199b007c57747c18f9e1f02605c72919fd1f061848ccd1816007c3e04d878b6a05fc0da4ccd861233343948cff1b0e07546b24cdd8c761dfa666c01f19b633741d3801f0e523fa448b8925211a3332875c6c70521407e31e877e901f3f2c496411b901e046a3f0c7e1011d33fe80f8dba994f407413643098e52007c1844bd784623dea36cc831194d0c2667f8bd7203e0c22351c6d90d45424e2bd856d09dd420e31691a28c1703bc08d45ab8b56182a82cd0591ec6499476e5059a0b208b41198f56a10316b491b48df91d6237a830c36d05ae09ea7dccfb91689416676482271da9415e1c981e522b13f868758b329f2b18cc3364f298032085a790c75102c6420a745c38d092139e635d9294993f1d644e64769871a3fb200fd10b168a0f3c00f4495875216c48409294803f45741e99087172e1da400f8195072612540e58c9f0fa2331473c82b304263fc466087af131e17a273cc01f092a2e5c64f8b99153a2ccc5ca8b73071a0e8c3ad85ad20ae24a43e14c9f832a09743d690991fe2480c727807b0905125624a9086941b0ea488e47bd80da466a24ac01f202e09741c987bd068e07641268ff904f61c0430086790d621f4424a8e8a8f7b0f4c00f825d053e06b43de8a0b85660c7a3dec01f04ba065480b8b970f7a282c8828a0d166643ac4c78b9517263e549394a0d8f5a09741c989c5178642fc64f81e70d5e09ea505c7d1141a282c73c47bd84ba0e4c3de87d10dfa09ec0e4898f1cf1007e885801f168937860378de09cd70e34735401f87a6007a763c463096938161c6859720b1329e49187ba9917010404f401f972e007c3b4c769153920a60778bf8803f045c00f81ba8433368472682351cb9007e584801f03ea0864319821b00ee01ec6454219803e086415981f510520c8c31e821b00ee322e2418b9916e60e9c7f04829822e007c645839304320acc0ca807b063a06b40ba821b0bae17642e58ca710520de484a81e502aa37663a282ea994f36847268e6d1bae397407782350f22329a645c071233508660fa82191bb24a5c84986331612322c8b68ec71e4208d4794401f822e007c0dd476983b20e4c1c68769136a0ba439481451fd2403c7f647698b2e0e341b685471ff21a0c830401fa33a07641258769049a0e4c08b8195234e46ac4da82e91982180c702801f00360074036815909061d043e891b18cc217a2702c393032a045c8d580a10cd21f443d68e05090546ae0ca81cf06da0dc415a85471ff21c1c3e885b7090601b4055909b005212544a051a783b2092c3b4824d022e01bc22f80a0a33b2c2408b919d172e06ec159831f032a05d40bf817b07260acc6608321172a263c4c58a9d17121c244948e1117321eb46e783791052079c84a82eb0092182413e4919923219b48d1c62f0f9946867ee8fe8a33f02b4854827ea33b2c24599919d15a90cd60fb83351eed46760fb90eb1eed466e1c984f7224a027c0f282e923330db413c476983b20e4c02180410ed146462da8780994718f403b821a991731cc6458cb919460e7c7f0518f828a0ba28c6c38d1fda20c493f51898022042a856c6bb2159460e2d583a90b5205bc8404e11874e496a64fc38d1c22403c64f517585aa0de28b6c0ef16e543ae19a8b949fc343ac7f0908ca2cb01b48b2516ba1ba45a60378188a2bb442c5a25159808209e28a4c0750159447612e829f202e039435d911d18d53e563d690bf229a4624250c1e709413c9e037918500260622784c071043939e666286db0dbe32fc3d78e7882333c2476d81191e4d3e4e7ca8f910de63e4a8a2c255049a44de03890a4a26b01c48ce511d9faa4a5288cc17b24dd442e1df90e0a17f0eec85f4cc58d563312882c3b90dc2426472f50eb8daa43aa881c0ef1ac943ee0bf83228ed33fe41b682e88ecb1d943b488cf21f543fe0078216a1d703bc14950e1822e06fa735cfed1fd205147354f2f8b6e0ef479750dd856a04e417450d987021eda86ac7790f993ee67dc8b948ac315843e147c1979607545fc4287850e1f02351c6a30d01434e10482a0a18f076413e50bf8dca1b8c73c50b98d5a09f2856c7510f9942661dd86e505423d2631e8dd29e5f3d247978dd2a1270ef42db926b1e92374a846c5ad247d422665a8c8b2462328a841c78521033f540d3506f8f0a486c0d345698ad215e424b5067839e3a4264fccb31b7e327a42dd29510b631aa831c0e50549418605990598f72403c24d50579fba1fdc2cb849b0f7202cc34191bc99831ec413083788df71bec7f248558c82094a414c39306f20ba40f290948fbb20a441c435782361f7442a4309998236ec5eb428786ae0a1c184503d874a06a281dc197056a3fba817c597071a407c0cf4e9d82123a72816c77906453c8679092971eed219e4338922a03f403c7f4501d90a620b280cc1e52135402603d821aa00f1d141764fc7972a0ccc5994fc586da0a827dcc33d15a930be1cc839b185d3e9e33c827a9f4b0e4c1b682d504f13d2610f891100ee120a797d135122201ec0da4ebf84ae0de275ac36d06be0dcc7294eab971205bc55e4ea586da0d7c1754e9d820e00a23f5c7eb0fe9)))) (q (q (q (ReplayFast.packedGroup 6 0x10c00d815c8ac31a4c6ab4287924a1ea42b082869aff0e043dc47218c761c826abc7350f69354e36a924c8f770e1c3dd4cd7876608141d485b10dfe3c841904ccb9996355c66d86951afd332e66b86911995335e6a98cd6a50f076c94352d18b324b4424b51b18cca46c296cc60d0d611b0636086438c861be296ac0210036043a968c3f309714b3e2628782890b16642c1848509e935ce39c8d72a5271a0c13e5223873e488a948c14509e91c7e38f8746a3d30e348f4528781b209e293fc72509960afa149c3ad07220a4a93ec2bb064149de10283b3202d24be1ce892e899b13343934307855a0cb418352738f5e0af41bc485b9fb2249442d526f870e36fa934d1f1201e225246fc8df0d3d3f968e98fe4a4cb07240e5824ca4bb076c06c827ca4a7043c0da524f808203727f6c2b906450b0e48b8827070a3fb41618fe8a4970ce41e252458e3a1dfa86ac3b721a9490e39687370b910b460a6873905a148fe31885e8a46f1b1c2535231801e043a6c3c3b51b0d1656945901d0b2948a610285650546066e1b6819aa44f0ecc1028345244e20ec4968785252a1d4435d92a0a44f0d141d485b118d6069c07281632437486c2b24fc5834a058c95286ff0f923f1290dc36d0dfd474e1c691d2a433131c26282bea41b081487692a5035a15923f6c14702961fb2905c211053d4826189829ea40709747fe827b0096181c0f851fd9fb22494837836d10b50a4e12e900d125220d442d428f85260d4c14751f7909e401492d51f58c0e09f230ac3fb0c2945b68b6884ea3e30e142c8814d033d47b61cb83c4a01b0e342cb87f71fba403242dc3a910b547a6745900f1b7d37061d08dc0a3c31cd467f51dd922e22fa806c49b201a1ee28ecc597247649b28eac7f7033d20ae02991ac859b20ac42f82cca3a71fdc7ee8fed05923fa28e8c6030e8d473e009801b013d20de2cb88368db3165c1c686d9093547161f283df09d946de025804905d146ae1ce925c9ba31b8c6e851a78c721b9a138c37d04e1468e0078158a33b038c4d5519b85da013c17551918b620ea40d34c6b875231aa8aec3fd02aa412288ec599092e15e427a508993560114174453f972a2dfc29f8b549f8f3f1c5a24e5b8bb218d472d80289acb42246b24d538d36354a885c6070c060bba00fc117037e0f4c00f51038a96130c880c3f3209142d60bd9286a113182435941e983d20bba843c63d0f05418e03d82a2925f24bc3e2419b8f92066a78ac1cd03960a82787c60d1cc13c2e108928700ea0a8a666c5b30f9932be94a83a90b62490a655c2a5054201dc14d423384663b624d5c2e921d607ba09ec2090545007e08b81bf003e2e5a08dc7b12201007e8438195027a0acc08d83ad071e26ac00f87d10f5a1f241bc819b85320c8200fd087032a04f41598ccd02360eb41c7801f1e162a7417682eb009e045c05f819b06ea370c85a82a49357421c0ca813d0566333408d83ad071e007c4d58cab0e023c2c54e8221022e02fc0cd82192216370a655cccd027a046c1d6838f210e06541598cab0e522a7405f859703363d0c1ba906299574574666480f852e42ba09ecb97027a333454e8db7172504f65cb8705199a421c4078cab153a046c09e80e5195d04f611087cf032a04f2655cf0b1999203e66687cf02360eb400f81171e1632ac4078a9c9e0b130c2a5859907e613b2407c0bf1e0a3f844074f0b8e5245723eec0ed0fba375273cc5d50d65399e4928e790f520e840c98fd9124a31ac18180e510da095c1524caf8b2e3d0a655d159223927160bd8175005126ae1c7811b075a1f3c15981170e9606ec78782ed05d6013c0e489ab1e161aec36f89c51fa2081437f8321035a05fc07185650efa0dd42f18e66938b0acc65c89c5178632d4655870902a624a474e88d31b0e32ba785c2b31e16271465581531d3a0a8c9628211005126ae1c782b305d60724176804f022e06ec3a5811b19fe440c4d58fd10dfe3c2c0f080e3197e1ebc7334f0f8e52440c10286ff1e160c840bf91709e171bfc0d692a89ccf0eb41c78fff05da0de40a98e669bab0e846ea4303874616c43c28303034d36ee6dd8f0f0f2e3c526ddc78d0f123c2a407ccb9178642244078dba827b0eb41c792cd054a0a8c962836d06ea3a94176804f15aa398c10481e1131e00a47298139027a06d48c88726995732ac3998cb4a2db245c2d69226a2bb2e5c67f8a9c9c8f1ebc72351598092012c1775103a20632da88cd1190549447685a80db0032098c9629119853e18e410e451b8b32146a885cc8b0082006406d51058e56233a08dc1172302046a881ccff178519d638e86750e8940b61de817f205921560418854a1f70df41e3506f8b620ea47ec892520dd43ae174861105d9438603e81889fa30ed488c4dc78566371a75fc25921d53596175860d1d2d329e1c592329817093412a807120a53026795826b1e39066e75f819a97974074138411b82362a72431c17f141507ee1ce83c68237045c08d81be83f307ec0fc92848237046c5cb419b87120bac17681d1028a066a08dcb09071e046c1c68ccd017e09646dd882d10a609b40e882eb05662f2a143c39f124a218c143886c97f3054c176419b994e066a5e5c1910f4e0e3466680bf04b236ec413882d10a609b40e882eb055621b41cf8b32905301b404f47c18b6a) (ReplayFast.packedGroup 6 0x385c6f988691d8920961b1837105da4db41b5831f120a38c47008e711bca39f40988789104924169b689051bf638dc6ef8e4505fa14241648d0c920b1e4417d8d311c2a376c70385ef05921c4448290f89a631e448898849117a34c42848e9b10d237aa698c2fb219234cc686876d0e6237c2314c5750af614b41b8836b063e18a474a8e711c6e381c74f8d2905f213fc698493580e6002c21489349a531e3c3cd8e809a4f0114005842926a9239672a862988623962173c8fd04fd07f61238e5c8017091c72e9375048608e4110800a810339c40358e3080c71e443c78e7280171bb41b583711c5e393430f91131bfe4d4c46e903901020c8473682fb0c5243e40fe80631caa375c005844d21ed002e7268e6d0f221eb472c800b1ca2110c4728d291cca1b54693400b80020114456800b21d2378c2678e6905ce42aa040c6ed1c9a444c6ff8f8901023954224913c810339348898dff0f5a23c487c9091050a0bd427c90ef1cca02048398dd6a6a7444c6ff87ad26e239b49b98e59064e146472a93530f014dd61218239048e088444188db1cba38bc726861f22c239a430893711cda4dcc72c84591ca240942f884cf07de13a401e8de2a6e7187c4df879b1ca243c44588e60a6e3187c3c8865921e217c473088b11ca14dbe3d887af03920f7c30985e8a6db187430f8e36a6d73a64743842f1b554da62f885ef1d1d4d9e34888888c5b18b431c824e8277187c09d520986da482223ac39d0b1211d29b2c6c510394d8e1cd85a51e593afe07b8ebea6c30e2c3498888a17f1eb485f535f8b4a1624973535d8b4a22229adc39120194d663fb8fdd113205860b08fe8a3db0ccc8f652859782169c23380bb0d16129c251806508164a129abc0330bee0fba645c2391915435e01982350c3a435c866535580de060a9a9c2f521f14d4617a86ed21f142463159090a5e3168c97892808dd716942df86eb0f0915de2d18576a69f166427651a38036468a815c0d704f9367e01f85fd20560fc23d9c19f071231a23c6c39303b2367a26dc5970b7240c47f4447587021ad42be88c3119a3f7443f90d90f1a0f121a8c53d0e66164c3d384bb0b3e4a3446088c3114a3f7426d87b70f660d4423a889ea1f70e04349887521f54d3647b88c6a697162c5095349877e06fa92dc3a924b5492e1bd924aa68f03dc92453458b3e14dc2de5343870a067a9a0c3a70af94cfe43f83c8a67b0d14906508d8e161f421ffc05f07fd1c3e1d3908c899b180c3874373857a13321b0c373009a1a0c1b0827e8b8b0ea42e244eb9e2a13aa3edc3830fb5209603588249113162444443c186fe0f02939c19724e5128630184a0a4cf168c93385bca6772d7429a8b90a277150489d533997d24b0c60b533787161eda99ac38903410f061e081a098ab168c2d2859f18a94cce8079288a66301ec7f1532f8fee126c059839304fe0db43844fd38e12126c1b68fd28e4f0adc3a08726a07b03ac81e504d918616fa0ffc1ff1d493e4682685be9f0718fc2f44ef9974615045ae4ef19f223b6c11a8f829dd33eac7748ef11df115ae2bc856b09e14cb61c4819ea5e34bc449645778aee16fa933d26711814cae2d19280a653168c1ce8f2ca64f3c6c1e4429583ee0a5298fc1c9263d40661c9827b203209fa992c22d1c5d4c8e1ce881c91af01dc46b532186da0acc72f5311a082094a91ac013056a054c4d5516781ba079491a91b694474c445115097898e459a7ddc2b7212d371e0ca8dc69e87162c7a14fb382b20bba7d5cfab1f6610bc7dd531f839a09ea778c42d1de13eae21a843b1f5507ee1c081faa63b1a0c02648d7a52e464c8ed483f907e235c7e1531b8cc2414a98cc6030c0e0baa98bd0310f6d41861c990608afb168c2be531585f61e446464f799ec23de41128edaa627087c291530183924c02988c54114614c3e0ef805481ab03540145167856a459a986c5a5255a0692985d05505454c263a182eaa60f16242c5858717e5425e3a0909694e716242c38a72a60b1d0c178517f903613bc17384ec82170044007810a89c745fc51844e189c613825fcc74117f138b61c98e2c97ff16242c5858517fd4c0e3fb81a0a603072c12552ff8fee24aa97ec3b70ee249f297dc37f06fa0e045e7504da09a069a97cc5a5255a069a97bc53d15314bd697a85370a7a2df28c3c7ad0566461a97acb8d0a622e0a76ad2f51eee3dec11a8ed4a5eb4bd476e822b1db14bd611682291f094bce2c4858718853a467ff8e9106f14bc644c85bea5df175c2e587449bb307240e78dd8a5db2b0429e8ab89bb317942e98dd8893f127c1c083c2a5d714f456952e98b4a0e6c973c5bf209a06a26a8c5890b0e16146a852e595e614dc57652af8b4a0e6c95748b991722e3429a8b58a00f0bb438e90eb200d4b8e44c85c09beb00646fa48159256205487d459581921a542ca52dd832a4b740da529380f61492504c38d0fee3f7424d8a0901664a4a41bc735106d3aae7558b329ae718443a34d199a3235cc68f4d198e6a34628c4c06d2312028296ec379062e4b72918c01124610436008800f02194b86010801b02154b7e15f8378a5bb04fc90cc723057d354e2d680ef1aa52ec60c881931761414603d9050a203486488052db8b6a43928fec3b323f93c8690e81ed2186202c0f5911c9a331ccc68c4d5789ee)) (q (ReplayFast.packedGroup 6 0x3a6421980e7048510764128da7085a36921bbc057022a0ddc6d38431085a36a40738da486ef015c21d8435087a3a0c0738e94825f04a413f41158852002c8e540e780160276097881a80af10a402b8da1001626a202bc9cf00ae10a421e80e7022a0274116837721ce38ca1bbc1c90c263e0c71741158016045440d936f06ee1e443c48d0d226604bc75443778aea0f840e4856d0f6215fc1bb86130e42002c40d812f1d5904563d787ad1d0a0bec08a8e9285f71e443c48e6f22663a3a04ec3e1080e002c3d8857f06ee15d42b681c91ca2206c309882b26de41fc8f982671f061c8416086170c6e11cc26782fb013a3a9c76084e51d7a1c4439f88ff0dda437c4818e12813b4dbc30b8613083a1954314809c883b41fc239800b1036099c46e88db11d21bb420e86770de61a7a20ec57507c207242b687b10afe0ddc3098721134e3e7475190df1206383a17dc8bd1c8619dc37988df0c51039e02b83e1080e10a43d8857f06ee15d42b687ad039217ac32485ed0c8e3e0c39088bd01ce0aa68468e8881cf002c1b58371105647cc07382df09ca0c847398ead05f6323202bc3e10f620dd42bf87af06ee15d41b5856d0f5a0dc40e483d7139e17c421d84231f061c842f486170c6e381c02b807d00f201cc20e8d9906520aa46ca8d9d1b6636bc182828b038633bc6758cf304061b243b1913e9c0f273c21d84291b42002c8e04423939e10dc21d84290c2218342e585f107ae108c8e1805700fa01fc0398d991b3a36a46d68db11b2a187c74f8daf0cee0a2c70385151b65381e0e18711060a172442682029a67002c05149cf927239724d4c073238124e60e486071a6502de89689a90849002e05b800b0852439c8534237939e24e2005c00b1caa41cc70380b7046e08ec11081c90c7e3e0c3068611222239748a7865a926b016c424465b9c9a39a46ff879700b624d432d51119cba44448a7d0f71cc14446019910d9c9a39a43cb80850cb6396488688dca1ef1ec43d686f10de61b9c73250739ca2002c05b81c920e5429e0058e54a0e7184c72a8f838f621ebc1f08f82831b1c14373400b801606346d04d318a321e1a002c68b000a23420c6c0b70476397405b82210c3a10d4839861326de18f4853818d22c242ac3cd87911d5a34c476250aba1e2196c04ec6f10f620274730418d816e41cc9b7863d041a08243d887af0c260f7c84584350c3a236c7c4818509f239b47328843225e37fc0c68dd6a14f02dc11b8e4c8f0f1ebc3d6863d063a1e1a839ce51044210d402f893520e5242e3d787ad121541ce30e8e3fa19a337637881fc921718f43be40b7816e38ba3efc04f23f514563d787ad022909163d787ad19b908fe21687f4816f002c05b8da0822b18ec28a877c816f091408a8435016e1bb446d861f1c7e08848884115816e1bb446d88472072091471f8221047e04548998e511cb22194734452b9d1e1e5474243ed8be210ec88441158f5e045485580e6822b1ebc855861f022a0fb421f8e54822b269c3388e9b1d2a10a408a43ed8c260dd41b1856d0af647cc47e84f104fe41ca11fce3f07da14ac11f43ed9c7e44cc05b8847207209141f684451ca90fb69b48e51087644242678552816f091471f80b7087a10ec72c83ed0a570d1c85343ed9ca208fe405812f80a60dd41b1890a81cf17b42f78eb9134e3a6a05bc2211c7e0914295808d8c3e017411f81c31ca244cc73490f70be200cc1eb88dd11c640e440180f922121fd40468473099e378c02782dd02ba04bc3ef80e7016e375c1f68dc2a2671ebc855452b848a38fc110852b0c3e44463d790f7215639a287bc7ad0bde195c49bc6f10fa114ae9b7861f00ba454c17a88db11c63e2440189371cca18dc31a8e551cda437c18d8dff1cb214ac6eb914f241e370a49bc93721df375c471880311b6187c02e90ef022e43dc1fb8dc2a1ef3e24309920f23de02ac72c8e55206e444403a8dfea1df0234016802f1b86378c24583eca1931ff47c4909109f21e02855c2df1ae5091671f82451cb941ce16e880a9e3f0f4c8534e9f8f620dd41b587ad0c6e445414f86ee9c930494489490ba41e242c13f452b9f12424427c852a9c7f002c70b82529c6f3c7c89941ab8b6206aa70bc70d03f9381e0058da09a671ec43d783e1247d34c630987af11c9349e31882529a1b1e240318e7d09ca4bba49ac8e310062122482c4771f3523962728744917b38cc71b89a71c7d21a602e8f3482d31ec43d68168909310ec8ab40cb80ba0f843d887af0f5a07249b785e90bd61844424886901961e1c28a88bc8197385c7628797019522f63d785750f5a15ec3bf852690d321243d787ad1d6e3a1c75987870066023c28a87ff1d4240e443248498f5e1eb44248eb71d0e1e1c21c85151d4121263d787ad087a10ec7498e850a2a1e1a412c43508763a0a314c5ed0de61952121cea1086a36a20fec7ad0fa1002e11082390486002c21481fd1a4e18a490f88e508520c9c41291f3064e2094273936d06e20dac18f87ad0f0213e47178e4d1bc643246ff48259caa10b472846299a4e07f40058429048608e411085750af624d49b6852d0c5220944348e55085210b47018e331cde444c17c85090f222124864854d117a37a43b684e90e223a3a434ce9f085a3a4a412c5750af614b48f98459099e139c4128e811c92) (ReplayFast.packedGroup 6 0x3acc6a0879909a61e2c6878e751d6e0b7417d8dee825f000c002852f080e1ebc2ba87ad0af604bc3ca878f0a9a36c4762822d1fe63912097ce5106ee0014297800300161ebc10c812f0c2247fc16f90930e9904be002852f0af615b427683770006101c23180571cd2029e2698d3e8007001400186110a5e108a003c4fb000e3902001c0050a5e0ddc2b6857b09da000c7438eb3014e045470640a789a614bc20385750af6058c27e852516f9000e0018e688057002c32382dd014e183409781ea80070014297857b0ada13b420385750f2a000c0b9816309fa1494015800500ae18743ca81c11c66134c8d441ef9c5e07061158e4c82e737fc08ac045001602060969184805735ec6b5873b09a6135c68d82dd1bd1000e002852f0af615b42768003022a39b2001c61d000a015c0059055000640dc6ff4003801618f478482f50af6101c2ba80050a5e415429287510f2a015c3d6888f112240e4411906d010201a472884d321d2000c0154081801641546ff402b89fa35bc2a18d6d02e6162437540059cb2070422e802b09ca3c7c002837700ae002c2f7861d0f5a1f4437882190cae238c40180810f2e39bc2838da28103187432b88e31006236c7c488dd20721e943d68cb5197a32ec2c4857d06aa39440408da083831394015800500ae1e943d681ef1a96353c6a685ef0c3a0f642c485a30b72230446189251fba1f0c3df834f06aa0e9c3dc86f30cee070446d88ed0dae126444f871313ee233a0f7c02b09ca3c7c3cb8e4c805713943d6802b0be217b4154402b8a02237446d88e32072200c313802b1cd1020630e8033221224d40c289d31f3612ec2d384670b1a1432015c00500ae002c0e4861123fe02040158e931bd200f422e8da500be452a01ecf890dda1ec43d787ad137a32742f4863d0c6a38cc7468fa90daa23c2015c00b23fe184402b87af0e8a133c1f783ed005600f401c81ef1b2e36e47a6823e8a031404313cea90a9b184421145018c3a015c73480810a01141e02f88488103002c8ff86110c3a3c7c00280570f5e141c7408e6f1bca00f43a284cf07de220c7c480811096242c70084f900d21052040c61d080e015c005836b0f5a0dc40408e31082a08b427c8da30f02192418f4507846a08ac717861100ae1ec43d781c90a0e36cc31e8745121617a42a589768a0f002c314450199ba195a17dce870bf6140471e806b0c56070c1ec856d0f5a15ec0a284d90fea13d444186ed1f120bec8488fa90c6a13e4758878105ea080c36a86cd1aee44146bc45018f5e1eb431e830f0efd0bee3d787ad0efa1dfc27c830f212238f211fc45d0485057664d8c930e7631f2053c04505ba473c0ae400586ee101c0fe86f10a0215340028ea1014e118a002c54d0a0207f4378862706ee0f6402b800b2266117417d85071b5636c42f887890ca6237446d90391f1208fc4218d971b32191c3ef84cf0009141e0fe85010a9a0bec899862706ee015c00586550c8e0b742f58e5d0a0e237481c9109099e056a32ac1fd0a02153417d91330c4e0ddc02b856d0af613d432a8eb31bde1fd44418f89030a13e42a74655a266189c2f8850711ba40e402b8de30fea39a217dc45d22661bc4313837700ae3a1c17d8da526d2194c46d8f89030a13e48a3805722660ddc74393690c4e1bc417d865311b63e244218e0308ba36940c284f90dda23744808e8f0e2215b42bd873f0582195427a854e8cab002c32385cb24020d2c71982f5045a43e22a6c50103fa1bc4313837700ae002c2b6857b1cb244cc32a8e8705f64da432988db1f12210c70186491b4a06142a684f50c8e172c9008e33045a326232ad1330c4e015c00586550c921a7c2f8873d099e1f7c4128db10a0e236c7c487d28a0f1bc402b85070ca51f4e31387d2904b133c2f886f10c4e1e2426c865311b63e246cb87d3830a153627c854c8e7b1a7c378865500161924899862707b2015c2b6857b000a191c27a8b50800b17c402b800b0b96183490080051b623ae4722910920422992002c5f10e221e2432988dd207224041f683ef07d21cf40028dac8d3f0ddc32a800b0c9244cc31383d900ae15b42bd8eb31b5617ec388869f11061f4c5a884f50c8e172c30692011d5e38f40e188cf0cee1c1475847d3899e13643ef8dee8d3f17ec02b87f5221237bc26787de8cab15d43a8857b080e14b42a845078f1239a2280ce5909ca39440fe83770a0217c4378862700ae39343c886550ca6236c7c488430d3e0862280c5f10de2189c1ec805700161e943d690cd11ba236c81c8f8910861f4c6c78e010c92368c019818513a60fb407c85070a021634233889f118216ec65c87630e161c1473b8e7b138619dc46847d38c4e1bc402b90cd11b63e2442185f10caa1a7c3e98da08d3f002c324869e8fa71bc402f90d68e431eb43e9469f8c5237ea32ac06b1e69029e0228e850be2189c02b856d0af6029c2768ea90f12194c46e88db20723e2411f88431bda47ec7044649808a11748654647809e4792314c04508ba46ea272ce5d06ef0ddc22d860709ca108c08ac57b0ada13b42ba84070ea2148c7288e59022a39a2272c60700163aec736442380161ebc8ff90930e890dde00591c684870294097c37506c604ba08ac4d30f1613ec6b540e7891609fa02bc057001610a48e3405786ee045402b936b1b56))) (q (q (ReplayFast.packedGroup 6 0x46f449d8e11129e05ce3e781be82d30e342cb93671b7e1a442ae847882770f8c25592d1128a04ec4a3415d8e66136a012c0b3131e04bc06080bf004904be2cb85df0ba21a0c3858bc10d621f44490848d0f5a22642df859d0b4a16844a08195135d00964c789770b2e179c2ef85d90ba2178c1ef812f12f2166425587450fb205745078a0113ba0f2c461935b004a279c37480ef0d8e3cc20aec59702ba17042df853d0b4227f20aec38d0b2e230c46387f71fba23dc3b49233117e05144ec8a0313fa27ac9ad878d13c627043638ffa827714f439985a109b504be1f183df092e27ec0978145231a1da44fc87f71062230c49185c11fd214bc39491c4825f0f7c1f2812f124222642e0852f0a7a13bc4fc412f871a0f7c1f28fe924661ca427a89f882530e741e241158b4225fa07cd00f1781039e3fb8fdd0ed213647f440cb8e52051481740b787be0f943fb8fdd0ed23fa40a2872909e902167cb85091e9501fe33c867b0549015e1c586930b121ee201ec609216500162fb8004805f122438584b28017002c65a8d7d0c9e352a005c00b1966192c64b400b8c9a19446a44007807e0fba001c00b0006184c40d837506c602dc00180f9000e00bc005882b05be47fc9b7805708aa114c21f807f0006114c003802f0f363972003c003019600f421f8006807b000c244803c800f04540948085005e002c001882b01f247fc9b7881b00ae0dd41b1800701ce1012003c2c1099e2b5c11a822b1b2e369c6ce80070c7a36ca094c0030196114c72e41158016000c40d84551162090a042c00b01f2000c41582df1c9901fe3d68de51cea368c7388d290c7a38c44d6822d010900be005800310361eb403f907f005e027625887d0805f002c07c91ff013a37b4001882b05be39cc9b7861700ae41fc22a8453087e36a47508e95005e08d402f808f1006238c25b86f10cae17b43858ea281f3002c001881b013a03e430986470ada15ec278840500ff122c244807e81f3393400180cb08a6397400180cb08aa114c10c936f01f218f431a843f013a185c30980571b4204548559161031a3aa208ace5511b63e2400180571cca38bc89790ee81f3000c065843f08a61154005809d01f2018c10c8ad681f315d42bd85231d663a8474c8eb70f3213ec5c640cb8016000c1b1861310360dd405bc67105cd0276005809d0005029e20c852280c7018c6948eac811b0e341e18bc0810b1ff49a890c880ff0dd41b1827e8007061449c8e5d0006023403f8e831d1a1c140b4407f811a01fc0018e550f621eb40ae81291b5d01fe0c2808d014e17b402b800b010a44cc03f8ebd016e1bc439040b780660f5c2f687ad016e390c0e1861f045a0174532820111ba236c75390390dda111428a935701f2454c64d8c9d1d821ccc3458764816f44b417a830f1d82186c3c487110ca6080446d8ea7120e11143b684f9084901fe3d887ad0c6e1bbc37382850de201fc99280571c5e017409d4085811a029c2f6812f088a0454222864100ae002c1b583711cf608d40b98085016e0c7c7098e4319120bf406541738c7e18ec72188691d8104be1f0808d014e015c3d887af039204bc30b85e90c2205ca0c6c7950f3639f20b9c6410106086401990f7221a196a097c6410106086405385ed00ae04bc81c88dd0cae43c487b863b036104be1f087b10f5e07247328e590c6e21942f486111cd1023605385ed0c82015c00586770de618640b98185011a39446d08e4d04320f5c019818d0cae40e44718803126a37fc0e08e5904022204337812f1cd107063d684450a2e32744dc913d192a23443b18e6c825f002c0e4861123fe04ba0c6c6190de617b402b81c911ba195c3298a65046a38c47c186111cfa1e5487384451ce502360c28173014e1bcc0c688db0dda015c6d0807f1c5e08b4046418d814e015c6d0807f14ca38ba0c2c0031ca905ce0018e5502bb011403984491a6501fe00585750af618fc896807f23f20c3c8349047088a149a097cf831bbd029e0018e55127239743d887ad014e04a631b818c822b439c74f40a78392029c08a8f0f1f0504560058e2f045a368422489a8814f394405380571cca186471f40a780ae002c46e90391cc23d346e1803901f211cc01ec70b0079020631c86ee807b1ec496c402b874e16242be400580722412001c0050a5e1534272861d000600142978377080e015c00587af0ada1eb42bd81c909da4da4015852b1d1e196446d88e11f1221ac81b8e030102135c6f4811508c636940ae831b030a0b0416e8e9309f239bc01e833f0b964272040c52f0af615b427680570016324c2318045010100ae002852f0af615b427684e50c3a000c1bb840700ae002c1ff80a7025e324c2318045005605cc47c879511ba236c45690391f1243a481b80391bb636e4094918482e718743d68df1126e436a097c4d309aa36c40158df0814f1394001800507fe187402b80a709a639f46d8879b022a3d1c70a88db1f1240da053c4e5000a14bc2bd856d09da000c1bb840700ae002c6498463022a14bc20385750af6149465484fd1c021e6c6564003800a14bc1bb84070016000c231812f1d0e36ac05391ff21262f546f740a782e60ddc0978e8700060014297840708c6015c2b6857b09da029c759417386ee04bc74380050a5e101c001846300ae15b42bd854d09da) (ReplayFast.packedGroup 6 0xa040e580030f621ebc1b185750f5a0dc42bd85f305f2183c7f385e905d2185c31e86590a46237483c800118fa345468881d7041a00ec683876b1be50006002865b0be63c7c01783ff05021ebc3d881cb000e0be430785e90c2e1964470906d11b63e2446e907900060dc41b18fe705d21d34267857b0aea18f429187291cb21eb42ff82c5121213ec0008c951a8e35142088543010e08242c4933719ea245c492870e858b39c41628dea8bff195c74042f980060dc41b18f1f05d6196c2f9802f07fe3964003828105f21a7c165861d217a014446d8f89206e17fc3a48e008bff0b1c3a48e1485f3000c1b883631e3e0bac32d802f07fe0a0468940079cb20a04017865b1e3e0be43298e51000e39321ffc7af0aea1eb42bd8ff300c5001e3cd82312422188c00383ff1ca9001e2f98da71b6217fc85e82c111ba40e400384cf0d71188e0388231237209446f142f9a1ce00ba140c65b005e3964218865484a3010c0c1402f8cb6190478f800306ea0d8c1b881ef0da6094437586770cf60be43118d9b1b5236c421b8da50c1e3f9c01788fd05d2365c6d68d9305021ad2311c00306ea15fc1b185750ada0dc42bd843d0876389c7548e850c1e3f9c01788fd05d237b475182810c461ad6162826b18c119ee739843d1b4519de6ce843d1c710be6001837106c61ca4175864104a207bc1b586771b3636a416384310cf6369c89e831f1b320be463d467780060dc41b1872905d607bc21e84351c4e3a5401886b50bfa19dc41e913d0dda444c7044703a00a1e12377cfe705d242c2375cf1f0cb607bc3208003159a1b4e78f80030cb6190412691ca8d9b1ebc2b6857b0e8e1ae430784ee8d6b39cc1638ea88d3f3a6c1638e708cef0dc41b583211ce638e433b8eac8cf736cc0018d9b1b460dac1b88d9d064219de11187028ce3001498091b08597000c1658e1f1c520b246ee42cba0460b1c1658de48cdf000c70e8dc304d6398232dce171cb9090631982411e11195e0018e2b058a37ca32ad0e71ca9194e0018e1c8c9f1ebc30788e48c93000c1ba836304f243cc21146479836327463785f71921190e0018e2f1c3a08946d0462b80863d42314c00504fe09ec05590648c4f0ec4666461b86da0d7c174405380a6206c8de91ac81ab001406780d48c33001430680368113001404480168c27004c86745fb800a4bf46e84337866e0f222fbc70f1faa3d122f7c37f23d9179e3ac92808ba3162c35a8f1b0ba1178e08283b92095177e1dc92208bb30e043a745d186fe04a228ac3ab0a2916561a08f228b1b168c4fa456f874e4d922a6c3ad202d14ae2d185be8a2b0d048ed450d8e664cda284c3d31ec63b741178f848a0f0f4c12a44d7901a135c1118bd68a0322fc29b87f089cb0e9c36a80ef210113663f887b888470dd421144d79eee089c7c244d58746207224cc11f002d11e62d085ba887f06dc3ec4425a606230a211c00304f5103e20e936a87df0e242ca43ed80060dd41b1827a87cb04140df43e38b120e049b143e18a624aec8f8433f87760cfa1efcf1b07890f6697f88c287af48e446143d58b3213d21e1c003235d0dde2c887391fed0d568f8925f09b90a4612c80f705210cfe37082a485f7096464042e791ea4b5a16ec38f05b90b7e1c088a885bb0acc1a082ec85530acc1a083ab063d0a3e81a85c084b703940d24243874e499a002c955000a267a11fc8c31fba2252042c0851f1908de09684b8845b0eb4813422b9e2214247804201876e48a20f5c12704f90706971892083633eac219843d08723eb20c6c5b30b05045621584311dd503e621b8ef281d316941d08f90816f03e43b44005800a263a012d3331255001608a802501d2001421484b4804b26142cc8025016e0616297816991861702074c0e9022a001421484b30256165c0b488c30b8216fc29785a1004a27f20b4c3df0fee3f743b48fe9178205143948683223a2612074c4af01d2165c4bf89790b42061482640e9895e04ac08a859703221e9c1ea893112fe25e42d084670b7e03a446088c30d061a5c34d868b1136227c3fb8fdd12ba1da424d8fe9006a04d4389816912d205448de881912c6233c43786d3250905a645f8996827707140e387e4822b00144c7853b0b82230c7ee838d2466265a074c59708f22f02002c005131d039e0768c6a804b0f7c1f29049019604ea002c597022a05a44bc802512ee0f541f183df1182230c46388cd10ae226c3fb8fdd01ce204c47b876909363fa45e081450166001439485fb0d06220c445911d092e24cc25584ad0ada15bc501894713fa36dc34280b50b4227640c680e90e621c544f5878d138206c407786c7051e047411686f8836327641c681910f4e278c12d935b1fe221cc4f9839713e103a62fd87eb119e1fb435f80e9081e12a20c6ca0313fa24cc1ea872b119e1afc3214169804a05a446181858fee3f7424d8477178105a62cb8114827716648e2412f87a64cba012c98f12ee165c097813b0166009425884ad0fb225e4064816913b627fc1c885a11ffa16fc4f288c11fb23d140db89b08277263c2cb849b0fee230c08ac1150b7d00964c7812f12ee0e342cb83df016600944a6813b128605a44a589450b4216fc46088c3124a1fdc7ee87691fd248cc0a28729128e13cc297854b1292061446a8236830b3f742cb88bf127a)) (q (ReplayFast.packedGroup 6 0x2a0c6ea8d6888470eb412e86bb09b20a7c03d81b50b3a108c2c585bf11861fdc9ad81a1069e20745d24423a08a2a3c26a8aa4846308c42c58589181d08c62df88c30fee08c46c4935b182108c640e834f074606845f340e184ba006c7f88219075a3fbc02485471f9e012c070838f1ffe079c723903b07fe0b1421d86bb046a4c1c1188423157e2e7c1498b9c8847108c5d28ac516da0e342d29366884720742e283a3155d08c654f8aa5150a202454b40e1875a06dc24740498e160eb41c78049043209dc177825d1c8e182400d803701c240ec1ff80d9023e12da070c11f04ee0bbc3048fff207619e437e80e1046100de1528037053d08d612e84231f9e079c10c801b075a40ec02583ff087608d43e8448fa136037488c44238432123c024821904ee0bbc30487290d0608d405983ad0d6201fc08f801f14f61b6451f4235843202cc1d6825d071e391c00d8fff20763314162801f21460ffc08f80d922b2406453d8a3f0e521a0c36c4233a6b6230a118c4d90375086600d83ad071e3ffc12e827903ca40ec7fc8ff10432446426c8fef0aea03fc0dd4219871e097413c81e5075a006c7238fff2076086432484d9020606ea10cd0a300ee1532024c25d00360e3c1d680491f4a0d841bc4049875a09740248fcf071e006c16a83790432035c3a54219875a09740248fcf071e006c16a8379033204ac8b34049875a006c12e804920760ffc37e812b1bcd04e608a8ee6805f14240178231046500be76482351eb5006e1c783710f5e000c175801b084618243a2838f06e2000c17483ad06ea006c13c91b70f5a054c35a87d080370e3c1b8800305d20dd43d683ad003600bc152809d8e0a1f4200dc7ad0fa20e3c1b8800305d2051417587af0036010c0aa87452632182410c82550e25006e1c7809d06e2000c174814500020bac3d787ad0da6006c0a9813903761d1498c86090cde1bbc6de86ff08ba112433a8e5921421baa377c09f04321bba369c3ad013a0dd439081bb0e7a1bf433786d28e7b0a9478a84d88e430e3c1b8800305d20bac3a181588e2719bc377cc6718d2318c8c68bba8dd74bd400f8a5c8da7000c3d887af00760b14380824d09ae26ca35ac00306ea108c13c86fd07fd027600087ad0139037600c800f01b91aa60b783310ec20e847f5469f87322052254c409095119ee7ed8f448cef180c812411d902e04722f4c59f0bd1196e26581770a4d19663ba876f0051195e2d2903c8cab02fc5e592be878f0e0443a83c68c9f168c26ec5850fe2225225dc531097616ec8ad84dc8c93097414f8ffd0c3209e2323c7f71fba1da47fa87b68c473f647a24591a68e3d121aac591029a0d52139c27304ea0de230bc62f0e4600a22ffc2ef103644722f9c07920d517a62c285bc8b8f1da42e3849a8a1712ec2cf850a800b00147164575800a419a2a1c0051d2113ae00289c489cf00146e844d9800a3a7221dc005217d10760028e528827001475a4411800a373a207c0051cad0ffe00284ea806f001401b436b800a104a18fc00525050b160028cbe8503001496541ef800a1aa20c7c00524e9021e0029094807700148454029800a17a2003c005005100061b887ad06d63c7c0008007058a063c14080870cb607bc3208003049a472401d841c831f44f418f818e858b001c7178f1f000e196c1b8836b064239b472680030c8209340f793148503001c32d86411e3e000c1ba836b049a0a7c0fe8281058a38bc6eb828b0e0a3992162c7511e3e196c00381ef000214bc00183630f5a0dc463c8c7718ea0b1437782eb18da1cd41ff42c59e3e196c00381ef18ee1eb463c8751010e000429782c50f2e0ffe63982f98b12168c2be85bd069e4c5a162ce6f0876472c6d1428186d6000c320824d03de0dc41908e2f1c9a4c547364087800e1baa040c5890b461362017c04923cd001e140865b0c823c7c001808104aa00bc00380870f5a08640d686468503196c3208f1f0006020412a802f000e402431c80011a62021c10c90e70501001e32d86411e3e000c04082550432021c017857506d61eb41b8800700ee06d4323408180e2021c0178f1f0cb600042ba836b010204b405081bb0022494a040c0811a62439c8e58221050204840d691888503000c7268e1d1cca39b472a8dd70be61e446fc90bc810f15fc2b6808700e207f43859121025a02840238497096902063d887ad0101021e78f865b21ce1904001821904aa103c01dc649000214bc78f800306c61eb41b881fd0c9e1c2c1758281059632146438c61190619bc2d1848b11aa31fa017cf1f0cb60004873864100060dd41b1836b06e207f4017821904aa00ec20787050e16193c32482a505d6049404382cb0503139c2a9408798c219bc24580de8077001478f865b00021904001802f04aa08640e5852f0f621ebc1b187ad06e2326464d8c9d192e16242d192c30b7a322446182131fba17a445f8c7d2612154a017c00121ce07f41ba87af0aea0dac3d6857b0e0a0a9409091cb0aa20824102877f037606b429640018002196c78f8e4d000608c470e4007a3260c8c10b4001805e439c0178e59000215ec2bf80030aea15b471180071e3e196c1ff828100761d442918d42807700bc000857b000615d43d787ad1fe638aa003c00309f213ec27e8e2b0f0e37da000c0051e3e196c01783ff000e) (ReplayFast.packedGroup 6 0x26744a9898d0b1606443d3897d0b420f6a431c7790a290f6e1ed904c90970d0400d4843a33607ba401cdd3098616dc24188030a4d20f63bc819890571e2c3db48258736127a40dc5b5014606d240cc4830cb201e405781cb021d205e1c08f2c901b16cc26183bd0146374c0da92db100714b42a5911486130ef43bc83088ffb06643ec4101870247b207ec10101fa001a180c589060222fa16ec14505b91ce6841866a89ff13fc3c243558e720d523c6c38125ad1bbe3488bc08b571d841d0816f0b551b6641a8f448cb316d49284643871e423a314c1dd0cca09522fdc74100450d7612e835d057209ec7fe804b000d1796208855909c90c7e18f85dba06a0faa2e9c39f03ee0a322c0c1d922890f762c9852a87b70f6c1ee887089d70e3444444e79a3234746b8873b1b0513662c4923b244910961d983452545108e1ce838108ea16241e287930f3248b49954411874e0f3636a881c86af1ab4814431f8b0e14aa16dc3d3003508a6061825906ae1b62112c37d2651088e1118ee3044a3dba111c22304523b3a117cf59045e3dfa162c87d1132168c2c485be851704141514015802a1e32140c0150cb109a600a862881ab005406a4227802a17ea0f7c01509d507ae00a86ee839b005427341cb802a13620e4c0150821063e00a831e8307005416240a3802a0a02014c01503dd009e00a818e804700540144007802a001a00ec06721f9005600a82210046009c051801d0fb1028e00a81c90396416411080a2804f005411081cb0392135c011c5db0ba639fa00ec0150442176c0118391003a4c7c2c08226803b0f34211401592ae00740e581c9002a0e4498f8683009a07341e9824d0e0e1f4200ac1bd037e005401387d90faa060c0f5828b05b6055a0c1c1bd037e255c00e85d3002a17940e487d90faa1ff4321828b08020e4c3a381eb069209a42a884f30306109479c41eb92ae00740e581c9049a092c38381ea8fe316242a085a10fe222fa3fec1cb039219a4969467b8cf622ca3fac6930fbd1fae44c83ca8fbf16247ef43c78d36164c1e347d38b120f2a2d8c9251fb216c43e981a68fbb48b492d47d3a4e21e12308c253008a09321e1c071008a18441e1431986320c4c1bc47c78392001c1318087237e086a07dc061015203ea3e2c639053a441a26fc2b92531121e243847d09be160a3d2c0330872438a3cbc013001e06223c6c197031e0d823c3c5a10b3e32823bec3b30f5e1eb482587b104ba0a7c01d83ed0d5640423b2c37f1e49179e19c83de83370edc0cd450b8a62142a139c00304e50dde2d185e6829b05341bb4115886604523a6c3652411185e0388c8a839f073c30b473f8086461232dc5b50cb506661dd81988b2b0eac2ca44138c0642ca1b3c36708251c860e58f828e271a9c6e641f9889245ba0e1c1c303f11bbe31e8e5a8dd70d94990456187061582183c37b060d1b661c58d908da74dbc90246b5856e2fe2250c6010941104e1ba84128cf3162456c4675898e13ba1efc3df0b79188e31188c08c87035c85c41cd839a073c3d683b106f117861dd8378850f1d6c14344238846008a248c5a11e5910ee2d192b487ff03bc7a143eb870a12421e0c3b510c505761a1815c872b0e046e587b685cf16241c0833905ce22fa180d03126890bfe29b92f885bf162486c428b832a0ffa00ec01d131509a61da81cb039e05fc7a9401d8bc20654011801d072a0ffc3ea401d8bc2008c0df843b07d60074195834305be008c0df843b25f625444ad83c50b160f0443b8269011a266a134c19103921a0c134826b1c3621b44b68961039607247ab85e505fe0c047a08f6b035a427c604828b1ecd18267ee929c8bc3008c0de45c58b1216f2284c7611ea910ee0e581cd077210ea274c5a30f890ffe3d683bd1ffd0fae011897083070ffc4c1401d803a4c04932845f12e900769808015003a10a40c143638b4a0e2c9b34023879e008a118c6d501ee1f1a031c259121d008e01182310046174c2f285090e8e39a2011c0630a120d8c2f085d3039e0724274834726020bac17483eb0e520514011866f13be40bc4d244e980c614241b183d30b8a176c2e9866d0396028c32140638a120d8c11384e90b8a0d0403145c59392073c0e482eb05d21ca40a2902f134513a61a3926480c7271c3d689cb06c6176c2f281cf03921dfc4db875b07a63adc17582e91bb213a403142278396072472e8e1d044e38ba051c015003a028c258809e8a1314241e881cd003a073c1bc801700470054011812701b514260e681cf07a20de41e981c903963f249808956884b109450889ef0e72281a212c42513d21ccc4f6448f9ed23df41128ede8877041414f44258e6a1cec5024423839a073c1c8931f263a0de21ffc967029a25421a7c32d07910b7e1cb839913c108d62cb82de846326544b38735133508660ed824a83331b843e6415d840a3c8a070c1970332001c24c92cc8037006c1b0812b0e96006a024c53d02b9006e00d83ad207609741c78fff1c8e3fc410c80b3046a01247e781e700960ffc35d843b058a038406b80d10a86108c1a78231148a2ee45f587dd17f908c61a785a3046210942c4934b17f63f5c5db442589aa17145d5434f8b16123c2d1881d0b7e0d3c212448f8b161424461848f26b634da284c5bf0b4a0f2c627448f9182230c7ec935b18be))))) (q (q (q (q (ReplayFast.packedGroup 6 0x230c49287f71fba227432b929d139226e48f889c6913b26dc4a78951135e254a32bcd51164e4b0c6848d0b113a339210ccf2f043113767e6865709ba2e8252ec39104fe097c4fc4a4da5ba15ec291457f879e0e444fc81bb04be02c42da8ff90afe4b748934a4b9b0e06ea524d0531361291e69389b184a626c41254a3f84a6092c30391389457021c134465799ce195c61d49ff8b82230c7ee89ff0cae30dc62888bf18a5284626580870af5039e4ad92ed01ce255a327c64f0ff64d045624a0f8b6624448209292809740a4025827a8b9b278429641f18b9a07c24f5c02100264b5440d422f8b6a06ea111c9eb044608ba503c07700da094a502c1db0499280e12e839124ae40a24d4c0030a0d1cf680a825d04a6095414e820903b61cf43899273004511fe5648adb08222b421bac27904fa0dd423f89a894030f745ce4161906a3f643fb8fdd118205824ffcc2d01d233b24fec25d10c2192471281db24e6001a358c3ad04ba0e44814860d00fe1ac20cbc1bb079e1f020a7c197029d27ee06c80d113f306ec1e7881a93ef07647528ff893eb06ec0d692da93e74104852852893df16d40da817d13de094c4f8c24d03b602824f7c5b5043e439c29149ed80da458a32bc5a5255a195a327cb0515f22c443278b0e8a772c1429d8afe93d7088c76b49e995921fec553460d84fe183413c49e791421aba4f2c5a3158915ee2bd927f06f1278e2c4858719ed2786264927f1982008a3ddc387070a2fb2167c2cf0f751e761c6879c93bf40d4745479d92524d6449642fd8f3a0bf43d146238c460f2a4eec18102f2259a4edd0d101c527660ec809b1f65274e1c98dc4939f0cf41ef49c58f9227124b6c74312d9272e261852300fa43922adc55b251926564ca85c0939335d46bc92251a5d271e9618be8938b1c4c14049c38b42119c25249c1a45e14f40e049bd9e0a032c881483d8b6620f24cac3cb132a16fa4dccd251af247c460b49b79a4635dc8f88c1493371de44cd49b3870212424d8c6070cd526be32792691829012e025909a935b2db459383eb154926a62468582934f0dfc45e496792ce03440034093812628a22f0c7ad04ba17824d2c70d1da9268e2d0924c933f1694973499b933614a24cec26104fd266e6e991150905265e586853d160926562d28fcd0a7a31124c7c18102f2001a4c6c3810b4223524c5d05b06510a9e13f827d04be079c0f280230146021c40d84c9054d261635286ab05021bf46e9421d857e175c10e498380ee021a37dc39d11821bec466497f949a29a42fb8a7492fb25f4514432985660ca2357c6af0d4e008a4b3c967000d25f629e8a3092f316242c28a7880b31dec3b980588ad315a429243f58d5e0fd42b44977800645d24bac70b04fd08fe11f85a116f525c63319053049519f633e871292db0fec9a7496982fa06b40518967810e38924b1c4c30b6a1964296852f0ea215f24b0d0e7222a405a4aecd67244a34aa4adcba30a7a2e1a4abcb770a7a2dba11fcd51174a2c9c11f8b8692ab2c342f28b7692a734042f28d6692a3339c2f28d16929f33ec2f28d5e847f08fc2df494da4d64a7c313494b8b12168436385b9269a3fea26cca47149213645254949810e0de239dc7350e762e0a197c331065e2b5a411c47f096d17263f685c8827f04fc14f417180121f82006c171104600324a3c6c724991c8e18a8723210d0f6e2fa83da87bb3a2c81a83dc928b0e140d045dd8b9e17724a1c6830ad10f6e1ed911e92830974382870b1cbe09ec2e581f091d71694475493d8fd222da1ebc3d7079524ee3fb8fd29273213c4198f4491d7168462347fb8b4a1fec32b48a18f5e42121edc8eb114103ee1ed80fa8b8f0f6c2e347e187b61f8249bc3db24851fb61ed87ec83870f6c0e1400d87b60032450c3db114122de1ed88b691a30f6c46845c987b61722451c3db1145233e1ed88ce8fd30f6c3f4493587720654356839304ba33148de8e4707da03640c1903b0e792046408849a92671b1c07788f292630ae40e54233846606fa487c8c3119a474c99f423384662e2244ecd53113a1c3a472c5a116e108ce4728b8f046628aa3fac38b0fe908ce54d8b7125721f4c1198aec85bb0b743b448e5971e239458387cf15362e345158b8b23d22d8c1c6858916e216841e580ef0d8e13ac46a88c111861a0c5be889b0fee129c24d890988ca241e05992d0920b1ca43418903a23a4b442b5c3f30aa215aa472cb8f160e2e442c488e492030e1c9b348ff8b16300a47ed00d118523d6159870891db081447648f18d761532476c20101ca3f12472c41116e1238628a93310b290d760c7835c91bf1b5492048dd8b5e1b1c07b8f4520be4932138c8150d2a03244958353203a09c244ac25d24ee159435d80e5249904fe09f889490e3162443848d5a46640c494648bd87323cb2454c13f045a1d3444ac07b0311222e36a932290ef0e3499448758d864c8a403c7f71fba201a2e2c3a501ee4d7a16fc8771182245c1e285c50f320b7a438d0432511201e1ed838d0b2e1da40d08dbf026200d4403430387521ea40c98fd9124a0c0c436486f8e1221aa162c2b30686335a0fdc2c503f50f661ec87ee9043068c0dd414b87b61cd4030884f205e2484098814b1f9605c424d9117104121ae41a89290f0a46443a881630a2921a6140880c87b7) (ReplayFast.packedGroup 6 0x269423f410b82160e4448a914900ea190c8cf90a924ad173652a8ca3258d13c600880a5037e12e43e784b50d5a0f3c1e98011072227ec13f825f08fe26940dd84df9b0e43fc40d447f8cf211fa18ccad915b62a1c1ee8ace807b19e44f44011802200f40884059922a15ec315403d8e96004401e806d037e0f3c8c08391035a0c6402c89ed01364b540878087145602ac450818f0ef6254218cc011037e46041c885cd00b1073e3bd83248083076c020827906da40b43e84059802206b42da874b007a01b40df83cf23020e444f6809b25aa043c0438a2b015609e47fc857b04e64864293894f0a5900f60088111037e460400881cf007a1d2c1c881ad00b2152c33489f5140e141c12992d52462021c001831513e5016600881ad037e16d48c081cf007a18a43e7874b09860e4418c85990d5a19f492e92d5145601dc03c824b24a24b1c0ec852f0ea201642e088c1118624947ee84dd0b4625543df922515f61b5459744dd954a2e94593884f17450c6600881ad037e46040e7803d0c521d2c1e7839106324b54918909b0c9d0c660df91810022073c01e9307035a16d431487cf113a426c11f9251258e14bc3a884f10b8227dc46088c3124a1fdc4d689552682489457d423f80f2410482e8252807b00f408880eb89860e442da81ad01d6152c78289f50a4a1c7431d92d5246201e43578a2a81d703ac2c089af258d00f6088874b09860f3c1c885b5035a08fc2a5852513ea01e496a92311456021c84d82791ff2000c1398157007a48642798441063108fe0d685b501d6160411f4319835a0f3c1c8850704a6077410684dd062a08fe40187d081d726e407592c6839f00440df9181039e08fa056d2e1149242a405685d71ff24b7a0e7c3910e96167435683ed24ba195c18c81bb039e19a45038d8b1456056c26f41cf8722167435683ed0e96195c18c925d0c524b545158077140e3f4451f83250e26073a32bc59d0cae12ac2a94657922a1674356925d0f9e0e4408885b525aa28ac03c8a070a52149433084c989921dfa2cec1110b3a0e442e6d2d50fa209a60bf85b521aa1de4816832506da01dc3e282688b3b04442ce89150e960f3c1c88657129e1f442da83cf07223cbc4e3824b0cc6199c0ec89c50b99195e3e885b51e5e094c12586630cce07644f089c50a4d16762a9859c847f08fc00881bf079e46041c8874b096e18a43348a070a0e094c00186570632083426e88a106f2063c15c82688caf06fc11f84b70cd246046c582530022281c3e7891514ca27ca315d2190a5908fe0008011230206fc3a5862b047e18a41c8831924620f3c84d92d50c9f14ec5038253010e083413488a1031d14ee383866109ba09fa18cc075035a02b48cf83190e0e094a11fc1bf0c561f3c0089181113a426c96a8159047e076430d8ff8847f195c11f853b0bca255a315c553002246042ce90770376266c3e8459d9372245429480eb8926094c31789b0802306fc0758011004206fc00884b90d5a49742ce80ea8023292c00845818ef21f42008c1bf0022065a278d245216619842c04011802206fc8c080eb096e08bc2a5852f0f9e0e44037862b1ea244840ed82790c36170446088c3124a226c3fb8fdd09e22824327895312ba48942f28cf08c9f356c1f58d2489e34c1c4b884438c9e2f62117c22f032e130c3a386690ada026c3a583cf072206ec4fc817704be1d2427884428adb07642c0824d2082148a278c6cd240d110e33484c309e213cc2b68443149a16042914747879e167426181db008206ec13e870713dd16767a88196843f2674374421980de01cc92840eb949603ac0df89fb01d606fc8c0801104321ab444e8a5c8433130c1e7839113f612e42a58f0513761f442d98a0f06ea094c0ec84470826148a075ca4b002206fc1e79181072212d42a58219096e1f3c31486690a0e094c6c580032082087c92885290cb216743a880eb13c616fc460892513b903ae3a387fb01d616242c389cd1ab51d1e56285e5156d087e82084c3043e01ec3a5852320a6291c2b385d7209e1d1c27849f1986630a494e8c3093bb2aac3c28b10939330f494e8c5c932b2a2c24d8b0e92e32a5c54a8d531549227600781db0a0e4c6c125483f801e076c52485070c66092a316c253210626c2008ca4b0021039e3e885b321aa1de4073857f93ba2722073c1db24ba18b4883401181ce06fc00880210022039c0df918113f6154c11b86ad0e1a49744f8857e8433003c0ed8970802306fc073883f230227ec25583cf0fa2065c0dd8177043200444b4483f81ce06fc25c87cf037e27ec2a981190a76255c2f2895a8c9f2f6c45f8bd281cf292c07344dd86da098419187730045039e53c80e708ba154a073c1bf230212dc3868a7913e21c2c1f687cf0e960f3c1c884b5012e026c0cb80e7218e43d44e940e782c6354435c8a47132a23047ec80e7113a193c4ff883f09b9291e2da8a4693e31124039904113e129e60df84b70e1a1f3c8c0850704a6362c20290411d8e29962978656948f05dc0438a4c92e325c428342198432206a4e4c32506460ae41058966938f16cc1e783910a0e094c6c581dd12222714107874b0b9926e68208a468043025c04d8967004227e24a7c44b129d26be8738a4692a30c9419182392331253e2269310913b35443a885810c9d195e6a885c11182)) (q (ReplayFast.packedGroup 6 0x25f44bc8a350d7228c4049815b14da3cec79f879103e34d0417c8a6881d70f4c1d78195072203ac05681d91b1601c40ee80a102b2021c4ec89d31c8e4bbc0c741dd8086186c82b40ad92fa02b2075c97d07a609340ec80ad8d7228c4049815b14da3cf2010c173003300840df80ad0fa200640df83cf07a6008400883910b66077407585b30ce6420c2a5866d0c0e193c30083f90c0609ec2798f0504be443a0eec39114ae294c52c86790796230c7ee929d146e2944088d255127503ae76a80a501d6152c10c4019837e008400c80ad815a1f42073cd871e52137a056c3910b66253486a87790c72402410d83f50dd2145400781f080331f4401080e722ca02b40df83cf07a616cc0758019001e27e2075d1a5224a195c26b40e7815a00843e881bf079e0f4c00885b31daa420c33686070942180c5188a6d091d02b60088021142d02ae1d38a6280db1b141214059832a196496d8079048a48644a44041a0824c4a010c1bf096e0084020805902220e441a280ad013601b496a826906ba28aa02cc041004212dc0df8111015a1d2c04d806d079e0e442da86cd25aa043c51580ab06ba09e47fc847f00b209ca056c11107a6039a020c021096e06fc056811107220d14073806d00820282073c0eb0b3902b605689ed004102b60008021037e0e441e983cf137220fc0738077092629241248633015a185c2da81ad142214b2073c3cf07a618b2010c4b7037e1c8401083ab068a039c04d85810afd039e25b8021037e0d141d580e680431c840ee84b7004206fa0eec4b70e4206fc0ee87d1079e0f4c82083910b66388448889c7041e199c11d83f506e9077625b8721037e0f4c125825303ba198c3e88391043d1c865258721096e06fc39e8071226a44dc050862706ba497239ec7d1037e0f3c8c08721208212dc2d98e211222271c10788448e4306fc25b91810e421f441e785b30e7a420c3ba8a050c4e18dc430c0a100de4b1a39ec73d049a211633589fb0c9d1cf61c881dd043f271431389fb043d1c860df9181079e18b63e885b30c591b9e3b9927c87eb0fd437446cd80da37f2169c3ed05a5132626485288cbb19940114617868e362a287cb2f16ee48945bd43f584c23e9a13bc3ab1141085e108821701120de201ec25d250e097480a8207039a49cc4b34011837e00441fa827706ba40a41f6803d089b03641d6825d07221d2c4fd81bb12620de201ec277037e00441fa835d2052036412e839104f60eb41e989fb0376006c3e8803d0c2e211439e8940807b09dc0df801104ba0fd41ae83ad072209ec81480d907a61d2c4fd801b037604242da857b07da072c0a792730fa235cc242854d0d761c0480581830cb6405429791a51daa2ffc2e0803d11863f743664277837e00444dd825d07220eb413b88a107ea0f4c00d81cf14960434226829d040a32ac501444d837e004422687050a99073e1e98d8702fe012c0e7818f0fa1073e10981ce889b0fd43e84277837606fc1c88011137609741d683d3003615ec1fa85b5089a428c2a68109020e06b4278804b0fa21aac3528707043b143c84d924f04ee004c283821c8a1f04241d6825d0722218428781cb140649cc32e80228a1f004c0ed821c809709741c8804a89e30eb412e839106f21f443d783ed0d56407c390852c889b06fc1c8801104ba0fd422687d10dfa012a226c1bf0b6a00444dd83ad07a6006c1fa822d036a18e40bb844d057e1c14809444d875a09741c8811b06f21b9c37e83ec87eb06fc00885b309e206ec0df83910e96004412e83ad07a6006c2bd83f50b66426428781ad089a189c40cce5f202a2712226c5b30f920a74296852712c21134225852f1daa1cf42e08ad911fa2a1a287c3ad04ba0e4485189fb036a05f44fe911889e343543bc83d30376361c0bf8405853a0c921fac1bf0f9e12da1aec6ad0fa1088e3418d3c842f0aec109835c82170844116403d8b82230c3fb89b709aa2cd2008c03d037e13c4008810b0956085c1e9839125aa48c48b2909b134a260c4ba4217837e042c01e83cf07a600440dd81978e1616d46c381b502fa101410b89a482171d2c2788011096e042c26191031e0a16648ff81970fa206363d6818c832f12dc411848104f9042e3e881bb037e16cc3d684b70e9600f41e783d309e200440cb810b22ca088c94b905b21a9088e0728bff0b663b5422d91df210619b41fa86070166088c4ab92b10795065e2d983cf07a6065c4fd8d8702fa3cbc2878ed50caf420c32b47fba10619b430382228a1f117c8d284d6807b13c4008803d0a1e12ac18c450f8fa200f601e81110b6a065483b923125aa13c40df87ad0f9e12dc28784c30a96166440c85828a1f00443e287be87eb14a429283f5138911fe1c880790832021c10f860d06eb1c4c1408626807b00440df847f037e0f3c1e984f1002212dc4fd803d0e9606fc1c885b513d606d40be896906ea1cfc8d2910304f2186c5658a8715b249a456943758a1e130c881804f06e9143e3e285c10232230c28787f706ea07945658a8723e22b4a3e2d2eb15ad1efe2e0877f91863f743a3cad70d9b2a1c569922f15b1195e336864f8c0247d223fc7cf08fd087e883821e8c7713dc8d282ee8c5716cc86a4405a2f646cc8c2410b835a042a0ffc40503fd13c625c81bf0f9e13c408885b5002202941e990770b9a) (ReplayFast.packedGroup 6 0x1e40e785a513c616fc466887f11863f745808b0f070221c43db8add0e522c343c6832b07020b9c8f6833d15f22bec6da8ac8839f01e408681cf07c62daa0e7c10d00f2161c97480f707c62de203cc079156a01e409acac1158613e455b80ad150903761c98a0901ba0442086cafd00f22cf459f8ab101d7161c31140dd83b20d32069c87125121a6c2ae847a819b2cf45a5887115c502365458b0d15f6162c3ad857680f301e4580807901ba0e645af930713662daa020cadd16060104587407981ba01e427c808d0b0e2a2c4af8b0316222c3c0c885a108ce1ea499192f10b7e1b2436788c11186227c3fb8fdd0e2e170c6bf90d9026a1a5c26880d281570e4c088408d8b0e04341cc85870b42222c40b8ba480f301e40468add15160094587408d87324bec2c3849101d501e603c8b03037e0e6454b8b7916ee03342c389c116de01dc5978333011a0e54348873516ea02ac58c419795162c3c0adc6ef1615039e195811080f313e403c8a8b161a02b458740798b0e16842df88c1113601e4466887f01cd056651a8aa507fe2bda0a8c8c30fee053e56e892b1515043654b8b7b06fe4ca2075ca970d3e2ba2073c0eb01ce269c55040eb934e2a3a073c3330791034e42e88b6819b0ef406980cd023e206a055c393130a02ac13f81e503ce097c130886880f316d486a8d870d7601e206ecb3f167a13e45488b4b169202b63d3819108ce16842c389c10b7e2304461889f0fee3f7424d8769117e3fa4063813502a21cac40f84c08157261413e4093804e09fa03cc0e51345012e5bc8b5f12362ba2020c5a110e1008612691b504a5006612e8216802306fc010801900820d5c35683ed089a06fc00c82db037e004400c80210082012c1c8825d0d5a09ec1f6835701b21f3c1d68a3500f2024c6558a33053a283426c4093898606542da81cb06f20af40a78d73090901e69a5897d1462024c9618a6d14de40bc51d404b93f60d5a020c1bf00421f3c00c80110096292c020884b00f1010602083ad0722097445081ce80f30eb451a810d142a283491382110536280a025c1bf00320b6c0df80110032008403c80e500821f3c1d6825d072215ec05585b5020e042402586fd0e0e1aac352854d1226087427840ab94e628cc51a84d90752267a03cc7cf0722428c35d8a73146a168c2df84d5118629bc8068a3a80b316cc86a87790809008602c802103761f4403bc17f0ef2200a02cc1bb004206fc00c84b70fa216640ca84c3075a09741c89099031a11bc02c8803101a05f494389132231016612e87c910310106026822306c100860df801905b602b200cc1bf003200443e780211436056c51a4021808200640df802107220ebc1e98077004201642a581bf0722004400c87cf008216d40ed83d303e24d2c1d784c301ba02ac07392670afa083c3a880eb0a461c1c32f8441089e05647bc906105aa13ca02cc1bf003201041e985b5075e0e4403c83c102fe361c02c85cc80f306fc1c88011003200843e7804103b60f4c0f8934b0156499c0cb81ad2462258c820807920ba028476a8617041d065e00881bf0b6a00849a581db072200643e7804107a607c4055857d0ea20ebc0da819702fa16d40ec82190a2e086c82986611b160774430421b8436092a0f8d34b1506291453b85a10b7a230c088cfdd0221076e0df8021075e010400c839107a6076c03bc077078205fc46b8d8683b7004400c81bf0f9e28d40558021008214bc51185b52696130c1e980dd032e27d43a8857681bb19a42b640418082004400c81bf0f9e28d406e8a150752484c4cf40dd8b1225fa020c021037e00641c883af008205fc6c380dd0a96196496d89eb2462106420d8773021e021c0c78e0a81bb06fc1c8801900420ebc2da804107a601dc6c3817f00221f3c51a934b144617341928751268207c45338a690e6a298203bcd8702fe01642a586690cb24b6c50389eb246210643b9818f145501666c3817f0b6a065400089ed13d648c402c90e700ee4b1c043831480b318a419286e704a628fc3bd8671031e14ec38980dd1455010600881bf003200843e78a35075e0e4405580410696076c2a5819713d606b49188058832f06fc1d780112696006440e8197041f293c36a8a5283b706fc1d7804101ce00641a58011014a269450b4041802206fc00c80210f9e16d451a80ab2696130c8c0820f0afa1d440ed854b0cd201020edd181002206fc00c80210f9e28d4055934b03b606b44b19041047e01e410d41db837e00641d785b523020e4400089eb032a06d40be821f20a6175c15f8379010e22740ed91210e1609f210fc21b0e1a094a10dd1210142076c502870704f908662da84c313ea272c291905d13dd083e0df80192302004401087cf0b6a28d4055934b098614bc51186690aee1d44020c9f50a4e08bc020825281570e8c055415b942a17dc51340e7a52e039a010c021037505661f6819506f2097c66085b50cb6149c15391b70145008600c8021015a004450b870d01d706fc1e983af01d61ef40ac4045808a07720acc5b5036a039c8c2804509ad03ae76a80e720ee235a056c011146229b435c809302b63ce2010c1bb037e00640108011075e27ac1c883d301d61c1c3348553015a431c4e98547236e0562075c3d3072203ac2a9820f03b2362c4ec81dd25de05648ca8c0a841f))) (q (q (ReplayFast.packedGroup 6 0x2c5c46188c1068247f40698c428097012c17b804b0146289c06180ad16f1012e05181590146004409481010f9e03342d08a2700962cfa094c041107a04060518011050e16841a685a10fde230c3fb8a1915123a2c57a40a3820210fc0808041077204143e0817d02ee06dc6c380a302c6161c09a834902520a1c17bc5a106990a1e2c38b7b08760a1a094c58715122b8457b819106fe0e5c26a87a90b464bc43f786bb11862334152887f04ae04a417b87e486930974825802722320a7c35d8ff903ea4c8c5938307167104d62c38b4d16522a4409a84d50fde1aec461904b0fee24ac57141e3a64e0f2a051c5b503321dd43b786e1107a1f3c1dc8195020a0a8c2ef8483258a41541b6835f04ca0d9c28e80a308e219940f18099031a09542cd834902aa4c121b4c1951b0e05fc1a5c223052e0aa217cc1df04a904d62d085a31a71040609a834b02021f642d283690b0e16fc4618fdd05f10da62d2804107820b6c2c385a50b7e230c3fb839106d22cdc5518b25074225141ba899e8783161c2df88c30fee230444d8391008218ac42586bb06d22a8c5bc8b2508ce129c4a2837581ca02cc3584369a01a2a7c4808a8c82030d641a540cd8b0e16fc06688cd10fe0404438837d174247b459b410195ea2bcc0808ae086b31f3c0de435795e624ac550431395e224ac54f42f985f20d34189434b837a01042d2834b0fde2e944618fdd25122bdc1c8900d15490d2e2d2834b069b161c2df887111864bfc551434b869613e457a8af3151225641d685a5071a08a47338fd915c2464463591fd02960d0456f434b875a169415ec25d10b608a209ec6df0279096e10292a50642058c12d874c85770ecc84742a789ee422214dc2150545092607f8103000d091608182070545006600180188453161c819421d8d8e1fd2106c897117d07062a085b880f3064441792aa8083010403c8b00821b070402b407980f200440208b5f144a2b9c1ff8a94811b0e2c46a407980822c04046804100f204342c48d59036e15542ac8b5f0d8e1644979410d808201e404981b71569024e1d2809281a70e3c1a082b30e122eb2046c0411602023403c80410f9e2db2049c99f01ee2d7a046c079036e01040868ab480830104049808d01862c3c056c58701a502360498041011a02b45344093808202340088adc80830234020809302b24a6c5ce83ef15450566049801102b22bd20adcaf30a7a2baa0acca8923d22bc2049c093146602b60128a128127004450c4041811a024c008804081270234008807909f2024c0ac80ef015a297c5408025148102b651980ad142505665748a97004a2de2049c7cf012609140ac409395d22de41148a26811b024c0468079036e13e455f815b150a2b0c0568ab682b7316c5da86911f9a13aa049c08d02b6161c2d285bf11823f647a2807901260e3c2c385a50b7e230c7ee8b792512083457440938b0e024a106c3d302222a5a049c5a5012616fa046c4b10119056e58785870b4a16fc4618fdd02b62a2a0a8cac325122aa2049c8c11fb23d140d188c31fba2de412488bf16310236259858700f21f3c049808d05c63be42d183a70b7e207446086d502a10236049807909661f3c046820d043a06dc61a421d8b0e06dc61592c31861083603c84b301260834046821d036e0e3c2e088c30fee1f3c5dc8c5f05360f4c088421d8b82230c7ee87cf09b9083604685c1118224942c3870f036e30fc9618c4a811b1f3c1068b11041a0ea4046420d8f9e17044608fd91e8a0546492850e812701e425987cf0b0e06dc049852f05c63be42d183a70aee16fc3a888c102a2082e5608541156505467ec83a72322058c29490e707a616c2049c0930b82230c3fb88c1124a01e40db84b30f9e054410e838f068208341a0838f041508762e088c31fba06dc3e78ac3139206dc2e088c1124a1c3c55b4151812617044618fdd118201e40db84b30f9e161c0a884dd036e170446088c302a20e944cf8fd91e8a24941d5929505120f4c3d481931132230483782ab06b22de41c6838717bd05467ec8f4507561f3c1c7834102a1083614d8bb90222317a105c7f7036e1c3c15e8c4d02222eba0a8c2b320de0a9c3848d68812701e40db84b30f9e024c03c83d30b82230c7ee80791622082c2d285c111863f743fb88c1124a01e41d5858707521e1483785b10ea20acc10e8a55088614a496381510aa615c42b38b0f09b628243b4872920fe4a42049c3450b82230c7ee809304172ea44f88c33071e23d2049c3450b82230c46083ab0f9e0f441a583a920de16c41b682b9057608341058151031e024a1a5cfdd1a0a340c5ee9289253a330c0888ce8867b18e480441e98e8605540f4431395121bbc57a42f995e24a245ce42e78d221a5457a419791863f740cb415182a21702171caff0a822c3215ecc2312562eba153cbfd1e8a2ee214dcc2712562ee2143ca9712562ba2139c3a7155509a62d087ee84c344ec5ac853d16a109265bb8ac11e8a2c32122c3a711bd07c62cf81f0805f0f4c017423f85c625da11dc5310bd108be2d0936084470eac321421f84720f0a10ec31320a1086e1bd87ba84330044119421784ba15920aec3b302b9083e1cf828683e3161425d40e186d203820eec3890ca9076e24d8bc1018e02ec34586971279073e07b8b78821b17dc5af4079821a) (ReplayFast.packedGroup 6 0x1c6436585f9119e239c34e8cff0f162dda1fac53509562d3a099c3a70de2162c93393410d961b440998219144e168c2c585bd11863f743fb92bd08fe0e343db871107b504ce2c583a724ce1b4436593410de21d643b183f514ea04cc1ed43f58b461bc495e8d6707b7168c2c585bd11863f7493387a903220e3404087b702760f6a158c58b16f615bc5ba428f851e4afa0a7c537174104ce1d387a904b20e242c581910c4a499c9a080811182230c46686cb0ed61a6443687f702760ac4099819e800b053c0028af8829f053c00283f5163112461fe83fb10d10fd62c5837f09210dde37486370a45053e5468005a692001425e8a8b09a2010426c8b071602189446088c3119a24943fb887f06ee053c2f78b1115f60fd458744d98a6e2c1a268c3bf098312bc3ec44bd961a00169a480050981113629b8a9a800b13641cc800509e22a5c2d08aa3153616241c085371e49001625e84f1068611342578343077e14dc97a84df171e2d8c00284d10fdd13c6257804089bf010429b92e50d3e2d8a26ec9bd174913069a484bd098213661df87d889ab2a2454b821d153d130626083bf095e4c1c0208ba115420d0c2df88c301bb0fd406e44d181ba230a260c4af09822a821a1c59f11c90ca60ba909686130ef46c3862b06121de40bf83290686416a226c39908991306579869f16d112f61df87d4897716345ba44a59632179459344a18b12162c5f244918b4222f2247c5a3146912163ac857c838704cc0e1447f999e4afc5fd447b99be4afc6094475a57624aa1bec37d15e911362c58764888714bc3d1443f874a49621dbd0c3076d024603a87e7012110ee07f92c488470d0415993190cda3e543178594876f202c0f6849685a305343fc82d0801b0524006403786da0adc01b42d1870a0b4219ec3b71e46476c19e87cc883f1afc35e8936838b07140e3886c84e70ea4139441b8e6a0e1c3ee4419950a05bc547440f871a0e2c54443c7870e0e3454643958b4e4a9a144caf30eb22bb2107caa10eb22a6a0d2cba10eb22e3a07ec38d0c8d032e0ec8ff913ee032c30d40e795c62d2c0128a908193032420f40c7818e2d9407380fd041e2e5c1448a2d034a2e52144c1b7153a2af43e782931731083e0738b65172e083c5ca81b7145a069600f81a5163d083e5848b65172e039c06380fd041e2e5455e8b1f05122ccc4c487cf173249b43ad8929125a27343fb8fdd107603cc8c88165153a0bd691785c685130e441a087cf153a2e64088886a841f2c2455e83870b262e541448b33055a0cc43e78b99041e4772144cb950e6a0e1c2c9898905ea1f3c5cc87dd01a62a7207ec0fd16c908d6144830281cf2d940638b9501ce28b400f8b1f172e06962c988bf12423f2c1f58a9c81cf2d1407380fd04ba2e5c2c98381037a04142f183c10d762e645b985ad072a24bc2b28fb881fb2bbc2078b9681cf2e545a28b09073206f40d28aef172e164c1c0839501fa2a745cc8235163e0e4c5b986d50e1e16b449780e712510e565ca8b4516663f1c1e383950e6a2c7a07ecb95168a0e0454e8235163e0fd41c982b3000a03f443c8b7f078a4634195918e878f2e545a28381166647b443c80dd153906965a28b0907320f1c5cb40c98be6032209ccee9036204e2064c63721ce0a8a063cb65172e031c2078aee818f2a743ec8b9717262d948f48a2d036e2af406487d9172e2d945c991e9145a06dc55e83d30dde24847e58769122e226c7ec86911c0a031c05d80b303221e9c2c989890d62006c5b980e5163e119c2d781a5094a051c44f81a900d2140c1d0800c881f009454e40c9961223745b940c38192030c0608a888193284c0648a18881b04c42e342358e6a0ce411a440b974a460c59b4317862e103a202c34504bd0fe6205840d12790fd615980fd07260792158c7a9074e4d0443987630ece0ac21f1c263000d0f3e1a18a0a878716dc0cc86e1020a0a2c18e848285ef0bdc25143c18dc2178a1cbcec30dd218e42ca4375872203f41a09194869b0e4407e834122610d26020823283b7103420581da84bf0ec4476400581fa00120f3d16b049507967ee87f71cd503f60ec81e4800b1eb41c98dc704be0edc1598195198203f417887410e8600140e486dd1ba503f60aa815303de03f424141e58f5a0e4c6e3825f076e0acc0ca8cc103ce07940e481ef1ba6262c24142f7881a102c25e81da85630ac445142df9182230c4928fdd0b52296c9448a6e850f14542ca861300f63f8c4d541598426153209ac59f0b423582051c34101550106025828700222b9c020813516cd010602580a3167a0a1c0088ae706fa0564020883d16d22cb45b591ed10fa22643e98b5e850f4c1c0258a950096028c59e804106fe4d8c55a81051b0e2cb41cb8f2d0b422d7a0acc04b16da012c0518b3d260e2dac5b4814b87020e742d1847508460b7c43c89251fba20ac995412983a61a4c7b240a38146012c5b3812900222b9c09acb6b045e2d7a094c04b02522b9c0db8ab50b4a028c5b3936116d504a60259307152a01040db8ab50b4a0e442df88c3201a2daa080c2b3068221ba069c84f122e3f648c8814b18d5033630488c281471f3c0258b6d0b46028c008804b015b2b9c51292b71529028e0db87cf00962db45b4804b156a0ea42d28b6b260e01042df857711861d6c7ee8b2d253a)) (q (ReplayFast.packedGroup 6 0x3f743fb88c1124a4cdc3948ac525861c3c5d782dd187d04765548ac31572047456241d9957e0dd454282bf156e2b045548ac30d8e0f2c46188c7141223dc0ec8ffb154d0e5e1a380ca86eb2afc1a8cab7045e2b0a1a6c05718410cd63118b7086130e342d289d725f216f481a817082c30e340b042f596f217dc5d242e399a614f466f42d38b12162c551428d8b16161460085f717ed070e7ee8fe9178217d43d38035074a064c12c80b90fca1a34146871503850afe2c4858b176d0abe2c488fe851f2e9c02b8bb684e72a1455488c9158507c62c583a50b4a4be44eb85bd00c203c44618fdd1192201a0cbc3810b1214c43a7417180c210340cf400d87124cd405c819f006a003205ec0bd15f105ae56e822f160502f600281bb017a2c34545858b02d62c44139813309e22c1a0b5c0450f9e02f60028aab0b4a05ac05e8b0082d72a2c586816b05c6265c26c89bd161d05ae545858b000a2aac2d28b0d008a0e3c2de88c302d62bec15983410e122c3a0b5c58b000a2aac2d285bd11863f743fb895f07424be44eb816502d60bd458740bd832e1fba022c005037900b62c485d8800b00140168045036e2bf2022c02d008a2c3405e804116022c1c26c85870b3e065c2dc40bd96162c3450d8b0f151627046db8b0515ba004410c84d90b3e491c27584db11861a0c39487f7132a0a3c3b440b583e2160a022c0b50f9e011205ac0b5036e011205ac02d008a2be405a8b0114362c4454583dd161d02d658780b50466167c2c48b0d1622136454580bd0d5a189496188c315f60d0499740b5802202d208ec38b03a902f650d8a8b257a2b7205aca1b15162b7495c8b02808b00b40028afc805b00b40db8045000a2c4a004c58b0b3e16fc46388f70d8214dc40988c11136226407786c7128e182c08e8ffb0df21bdc25384a9016a02f4004808f02e217b42b184690ffe23a446886a10e561d54157871a80f31c9415f402d808a28741698045000a01e410c8b13151a1f3c5908b231632162c2cf85bf118e23dc36085371026230444d896501de1b1c254811d0c160fbc37c8ffb005a00241fb80b50ac611a432287e10ffe2344592872b0eaa0abc3d542d3808a28740228adf151a0ac695c8b18851f0514059890281bb1624099402b8a6e1d640154079808a129450e404580f2001406e8044843b2a5c5448a9f043a2a8a06ec1b71522162c59f85a1051e0ac45a182d30b76230c06e8b4a85631304020428f8b4206dc548858b15c60a3c5a182d3056211d459e42b1895e0ac2147c1b709e20ac20f8c57907fd079e2cf92f517fe16f446188a503ce1c245d08ff71709079e5508ff7153107262cf85890b7e230c7ee87f703923a2c7f48b690e662d820e4caa1152a0d4454c411183c24c22087c49b178202cc4a1410d821a2bd41478aa2821b021c08689c115d636dc5c0410d9512043454f408797362bcc6db8aa0808b01e40df87cf07a60c2410c859f00220e3c1de87ad032a01141598375069a0e5c66081450e52374c0e481f10e864bd454c84db1709011610c80111e5e04440ec81e70496120c6f0804525aa043c0438e4a8223044459b8ba1066a2b62088c59f0b1216fc461811115422a5c54f8a870a6e252a1ffc5990ad613d21f7c0ef094d0c26184804106861f3c98385bf11861fdc7ee831307fe28941f78a1287ff01041a1844d26c213543778ae686130e3c3e783d3061228bc5198a19043a289a184c44d097a16241ff8f2f05660c2411983430a6e4d142089361118611e63848a8887ff11342c483ff097a11e411983430a6e4d142089361118e2ba447b894b023a1b1c37c8855158d11e62db87ad032a146c236847905021d0c78284b888f30ef44f5847f08f10ffe22684bd09aa27045b783ff15d512f65bb8af307fe2a82242c909094d0e5e1cb867f044511fe6e985b7077a1eb40ca851b100611bc236817d000e1ba40ef9083049911e66e985b7077a1eb40ca8485097611e423f851b100611bc0d6881b02aa440c25c44bb9daa135c6f091a4890b420c895447f8f8a170446187f7090a31a423f83ff178d12162e088c31fba04346338bbb245e318a23ccc65178a0ffc65243ef87de2862226caf515460ffc5bc431386262d9a208ca9f257a2bc21facb4b16822b8c2868b4885a714dc5a442b196962b8c10e8b46826714dc2424079800a01e409981b71521083e38784ba83ab168c46a413380f204ca08ec0ef023a11e2099caa5026600445448a1303aa2a5a099caa11546083c226802a80f3001403c81330b1606dc2088b4c838316840e0426d966a48bc59841dd95d648cc57941c79fba1fdc1c6849b0ed21ee405981450d0617fa0a7c5a9165104ce03c8005036e2cfa03cc00500f2053c0e381331469071e2c585e507962db44ef8ba4829f053c51a83a70daa162c40e414f8b160ffc07785e50796230446188570fa2065457b8b4d174a1ab41d7932f06820d1c1698b3915b6095c2e9407980f22dec099c1330b460104119814f144a08a44928e111461053e0e38537029e0f745b441c78de20e9c020858b24ce4d0436586d10ec606942d1858b0b7a230c3fb92bd1d160f6a099c58b0ade2d9c5008a2e80f30ac45bd847302660fd410c8ae9144e09641c483a70b461ea4378858b257e02fc03c8827105a07740e3892510a61f0c274826d0c42) (ReplayFast.packedGroup 6 0x6bc1b687d109720fcc09f84631daa14bc06e8168827f4c6448c40dd821a1c2406e8a58821b2f1c5e28bbf045e2eea06ec7f7041d01561e98055014f120c3e8405580020b04015801b09f24bd42a7838f077201541598423216a467415391b71de2046450b40558f2e4674010c36d027d000600082ff036e08ca000c021008216d417f82c1005604341dc8195014e041c08481530002146c2368055068e06b484b81cb02aa077c179861b0e861d040c190d30045015602082c10056029c08380210212054c17f81b7014a06542da80010a3616640868011071e0ee423e8481035a425c1e981cb02aa037481f805505ae0de414b89a5030a0cfe19f8396814f0104010859905fe0434160802b036e00441c785b50f9e0ee40ca8d8707a6029c000851b08de206c0aa80dd07fa40fc29787290e861d040c1922b06da17044618fdd06924d2c51993371472123c26d4397950e1c2452c43498b82230c1a482d306d33f743fb8177266e2f245e692c317a10d2646187f7257e1c2457a433f8fee2a1c107d2bf0e1231a2010c10d058200ac02082ff00420d22024c7f717fe4afc384804882cf0d1c1c789a902cd05de99c847a8093083c0244021868e16d40db87cf071e0ee4255870d0e0a154c0008e6306d200848738209067e06b40bb92c52456001c1b681df05d20944283434985fe06dc008810d0082056c255870d0aa602943df83d31de1043617f81b706920434119417d898606542cc818d08da1242086c219058200ac0be8107021212e408681538a96440c06e815286ef0ee425d845f0ff50b6614e8f491c9d07ae0ad87be82fb0bfc1c782c100560ddc25c80a789860ee43e0817702fa16d40ca854b05b23c1406e896d02361d0401181eb014d0dde10c810d82b61704043c8c31fba043451980871452103c91943519de21d1a0a9c153000d059e08481070772065412a835104a5056e4be815b12ae4ae40b34351852e077c2a1433f8992149219aca87142e3d0c56342ff858200ac0df87d905fe01045b1819916862e442c3839d26461aec2f18aed102a2a6a17fc4c1037d0bc63ea8199820a16dc1e1833f0dc20664241836d06be0a8c47d863d00f641d4178841705d90bd612e8393127d0a365b1828d15350b8e752829e8387098c7124167a5ee2a8206ec4c322b9012e1f78af4808b2afc1a88aa880570114025859f017a001406e83ab05660d040e1802b074a0b8c26782dd1182230c7ec906f0fee069c6e489a1154a2e940b681670b8d0b8e11d88c1118641bc7ee81ce80572b04561802b1589070e02287cf038509ce9a287ef16d1070e0258335017a012c02280dd000a09cc0e184cf074a3d145bb8a9716f225ec17141c3874a0d04159838f09f24bd45ff92f902c60aa428a9007028a468c0f391930e5226d40e1426d95861c2454240dd809602f4002837701ba0e94205858904da133c17a918302de0bfc5d140dd95822abc5618ac5073e03721bbc0450f9e011402580bd000a09cc1d2826d099e0bd46e083359fb2230416e42f592d62cd459b8a8f05c714dc2c4830884db13e497a823b17fe4be4461841902de3f741368b3684e72afc56082bf15862a1429b934511861fdc7ee849b04e602cc1cb8aa712962ada043cba1010e28c216ec59f248e16fc157c589174108ee11d859f09f24bd42de8589170909ce1398abe8097012c00280bd055e0cd455d428d95da00945c742438d2213ac54d4235846604be25688b8809704bc239804a841f337c17192c3199101266718bd119c2012466a41f1948628f451c808d1481073e5d28b87154a48bc5d1412f817a0114097804105ba073c3e781f109861664107852f05ea162411a8a9716ee26f42a08b4e846b17dc7a28aa501fa20d2107c3a50b4a0bd42c4820e83e307c414683a50b4a083e4eb85bd01ee230446182f516f62a5c1de8243071a08d459741cf839e02f20eec40f03ba015c5c08a9f245e2e6a0e7c041039e0bd42c483770a5e17144ab84c30b322a5c10780fd12510dde2c483a50b4a275c2de80f706ed0ef61c783ab05660d04837870917f90dde4608925041f083c5bd41f192ae17dc4ad41cf8082045c2d983db01ae0d840e783bd01ee07c4297837712ad07c65ba8a9712f607c21dec1cf0b1216cc02083a513ae14bc1de83778986166433e8376877b0e942c489d70c46255a0e7c0410b660e941de84c30b3219f41bb852f039e0fda1bbc4c30b6625b414083770c4d0fde2d292b287b701041d281c3098616641fb83ff07b616242d281a913ae20d429780fd15110ffe1fb80410386166426185a507fe03dc206d36116e90ffe2c483a50b4a06a44eb88350a5e03f410e43f787ee162c6078bfb1d7e2f3a1fbc3ef0c46333a1f7cb9d1d7e2de20e1c3a517fe0ef40e1815b13ae0f6e07b8ae883872ffc2d281c301ee255c2de88c31fba015c5ba41c3871609643d383a50b4a064c1c781a913ae20d441c89570fee1f9442c8ebf05562a7c384876902c24cd41a081c31a590ef65ff8375874a073c4cf42dd800a06ea16cd10305b23c12147c681004507661478bb2825f011405e8005158207643e7804103b22b0c09792ed041626f4542412f80820afc56189e50de216f446088c3124a0b7409783a72682090c38787570ea61b2c1ed8bae825f309c5dc86ad025d0b764f285bd1186)))) (q (q (q (ReplayFast.packedGroup 6 0xaec00182ea81b7475446140c99dd204e40d8811501f1030e2d1813480ab015400340ad84e22bb204dc09b15ed029e020828c814b2b9c5b588c91529026e5b68871174902161b38e5e80f704b4129405581aa070a024c09905f100a698c8e968037053c5a6400f8482091c1714001858200ac00781b700aa000427c82f0801f003c159800109f20654160802b037e0f4c00d81ad069642bc4858514803706fc1e9800f0566000427c82c10056006c09f86fe8037003c15982c1005606fc1e990b5032a0ee41c7811b00aa1f3c42580290002167c27c81af054e02b416e89a51186084c3fb83570a6e006c19480dd000e26ac13192c5047e1c04017401b837e0f4c1c7854f0149003e02a800109f20b0401580c9001e012402a8029000213e4160802b077206dc3e783d30f023eec00d81ad212e036c0e5401b871e04f40cc8251053e0a9410386fd030607846de81e91c760282007c04900aa00a400084f9058200ac00780e5020a041c0d981ad037e425c1c787cf07a60b740e5878100362304461815503d23eec492889b0fee060c287810901be0154000859f09f20b04015808501860d5c4e1822b032a154403d83710dd6175432f847109c236ec78b8f130f223c32042ca25152a4af4573407b8772065408d82ed05d211c400184e0801f015400084f9058200ac064804900aa00a400084f9058200ac1dc838f036e1f3c1e9878100363eec91a8199035e01ec0da85710ace0b7446187f7001e026c04280a7021314dc1ab8b68814f0b0401583d300361e041c780a7028a26ac38286ea814f1fdc06f9307014e030c1ab819d1b760da450940a7952a1da45b5409b87c64462007c2dd260e167c160802b001e055488c836d0c360bb48bf87290a5e026c06181431186029c1b4409b952a136c5b5407b8f2e46140c4807b1da9021636f829a8093012400084f900aa0b04064802a809301540148001058200ac1c781b70f9e0f4c11d801b010a046408381090e1a12d40b3809b0aea0124512814385be28d2024c23b11861fdc6a884f925ea167c02481c902ed0466042800100aa00a411d88c3058200ac1e9801b1aa21f3c0db838f0b3e13e41dc811903be0b0401583b9036a15c402a813d071e000427c854f00521c3438284b51cc60a8c962922b000e15d48238143028a07fc0f384630e5208e417541df9fba4bd4160802b0042038c176872903e201241b44119836e036e0ef870d096a026c283408580020154014823b11861fdc160802b07a6006c27c81b7071e4bd42a781eb010a0424052c70d0e0a3bc431d82a725de1baa042c02900aa000411d88c30fee0b0401583d3003607ac7ee81b701be0e3c27c92f50a9e167c1dc80850e1a1c1477882a3013f01c404f4085858200ac007911906da466c1538729023207c2014c0290566015400084f9058200ac06483d3014a1bfc0d6813e8053021402a82c10056000427c80db01920ee43e783d30f023eec16b81ad212e072c0aa81e903be060c30d82a1041200a414742d7871e04f40cc802904a20a7c15286db00761d0c0f0861484a30db4088836681b7015400084f9058200ac05280c985e206fa052c08500aa0b040158935000213e41c781b707a648d406d81cb07fa0b0401584ab0e1a22e42a880c9014a3bc42e088cb1dd2230c3948c9b23422ef206dc3d301b506661c7870124560a8c1b682650c664c6401140db871e0b0401584ab0e1a1c1445c8551014a48ac2e08ef106da0cfc461408581b606b4160802b020a000427c8195037e0f4c04282b3069642bc4858d8c810b0b04015800100aa036c08281ad037e1f3c27c878125ea153c25580c90109036e00084f900aa0b0401580db0332083e0db87d481b70b0401583b9041e06d42b98567037e0f4c02a838f000213e497a854f126a12ac385870d0e0a4b14915836d05ae398c12881df23e6036c24b425184aa094417442d78f7e029477841f183e23fa4519420f8002167c27c92f500aa06fc5ff85bd11863f741e9838f0a9e0b040158935077212ac386870501924b1491582a306da01ec107813f0f2e062407180db26aa4374176811923e61ca40f88ee909b629c2107c0a506a107ae5438acf12562b1a0d7c319142d06161c4858b033d054e5d08b9b26ce2da206ed19b03d217ea053c8c30fee2304492858b2556126c66485a919c5021e0e684c502a501563ec81b7096e1f6402a80a7071e07f400084f9058200ac1dc819501ba0d1c0439097039605540ef82f303d2186c17487410fa205a40e687231ba5021e02a82c1005603741a3801b020a00042cf84f925ea021a06ec3d3058200ac02a80a7032a07f41a580dd212e072c08280e50772006c0d987d105b207a448c84bb066905a61b682b7039a0a8206ec00109f24bd42a782c10056015408287d10b6e0b641e9801b03d612ec1bb8672814f06b402ac1b7014e01541a382c10056006c1c7800109f20ee40ca813f0f2e37d401080dd01b6046c08887d10d664b442bc81531ba60a8c47d863d20ea0bb20a9d0c10e4e073209fc347071e0acc99e82050aca0a8c13191711085037600084f925ea0b040158055068e006c2cf808797fe021c2de405587a6029c160802b071e065402a87d1230e066c9858dd280ab000427c82c10056006c1c78055246a062403d916921c2006c1c783b9053e) (ReplayFast.packedGroup 6 0x1dbc3ba828106ce1a8a000c00f001a14bc03d84ab005a0b4c00085411676052c5ad402d801e1f3c007807b001a14bc0168001011b12ac45c4001974216240008ac10b32130c04680fd154102362d2904c805b003429b82350002003c00680950a820b0401583ad071e01ec2cc852f098612ac77c8b5b005a2cac15982c510d645fc0f28a92805b16244b984cf058200ac0168a9280f70264007800d17fe000497685a5058200ac3e7895b00f62e0c5d08aa102c2103c3ce919118d61e1494a816301ca1d4435d922b0a2a16fc12b8b350606230203dc2c100560eb41c78bff0b4a14f497b8981170a00b408080ce805b0e343ad8e67218a27344138170801b00040de800f0f9e00040de802d001a029403d84cf058202345d089930b120c2455040a585a60d0415982c100560e3c2d285bd1182230c8fe8ba50e122a92046c2d3099e0b042d285bd11861fdc03d92f913ae018404692c302ca2e944d085c7154902364b58b3706122a3a016c00f00022b040168359158900b60008ac30b12168c96180990b7a2abc1c788c305660d04136400d80022ffc00683430b7a230c7ee808d014a0fd40168b83171a065c5d0402d97fe003400782c100560a1400086f1005a0d0c2de88c31fba023405283f5255e03941cd88cd10fe1b8406a92a917fe16f44618fdd25f6273c3a340a58002003c160802b050a1bc43e7802c811b2b045618aa9194e2ae2016cbff016231540c985bd011a230c3d483a91fba499c2be92f913ae18840d28289071602043db813b0d1a17d438888b711a223bc36b849d232e04dc282885d24662e32006cbff001e0004160802b001a1f3c41e80a50b4a16f446188cd1fba21fc1fa80d5005a2e8206ac5a5019e0ccc8f6878d06f902965608ab115862ae44c68ab6801b13e45ff8001058200ac05885a50b7a230c7ee808d014a0fd45ff85a50b7a23047ec919118d601841d488c30fee4bec1ef86fb065647f4006408d97462e9457b808d170d033e59b8b31011a2b82058c11d1581029600787cf00020b4c05285a50b7a230c7ee81cf05a60004160802b001e1f3c05285a50b7a230c3fb88c1124a3f641d684f9232231ac3c2816300c21d4428a800d2586399c550838915e500365478b3112d6003457040a595822b0c5428ab9158a0e340ea4099800206f204ac4ab041502165788025173901ee1d48118801f00040de800f260e000403d80491186167c7ee8085118224943fb8313014a0d5c92d809b05ce3f646e080950d6e0b04015838f0682097c21181eb0c9a3e6204acb2d15c24a2459b408582a22ad203dc04115762d8c5c58aed06c62e3a024c59f04e5003e084807b03fa0004160802b037a003c02487d105660f4c1d6838f010a08140ae83cf0402044418b808782061262042c2b3075a0e3c02a923502ce1f243b887771e16035400b800703d21072024c2b307a60e3c02a87d10c56218c09c86e301ba263a007c001021201ec0de82c10056003c297812f07a607f426187d112da021404a804880ab098c07f846f019e02c201bc103006d003e084807b00020b0401581bd075a0f4c0838187212e1f4407c8099010e07a40078207053a015204cc43b048a035400383fd02aa026498740f98002042403d81bd07a6041c07c874307f604f42a8867309e6051409a8114821b167c47540f98002042403d81bd058200ac1c783ad07a6041c3e88087087612b42a8867301f23a5c46581690dd608542ba40f980021ca409a8787021a19e42de88c111863f647ee80f91fd232c46e08c8e820f0004084807b037a0f4c160802b075a0e3c2cc81fd09861f4409c8107009202542e781e90222003c128836f040e150c237818c812b04e40bb404982720eb41c780490286048404a812701c2070c2a180070d6a0942083c2c10056000403d81bd071e0f4c3e8813909861664042874307f625b4782903f0ce6051408a81071e1200bc16a85c10002230c09f82d30fee05e423c8af482f316949968aa326c22a7a09fcfdd0fee0afc0ec81c7033e0e246124115821a19e408a88c30b7a16942d08c1c822b1fdc0e387b2810b04e40428fbb022901ee03d8109095a098209ac12d1de101ee084813f0fb20f4c2e088c30fee3f7403d8135025a36f209ad10b028a04d40ee8aa2826b2ffc3b4819f07122bd2007c1e1049a092c3018121001d01ee160802b021204d43e8813f0fb20f4c1c783bb03fa01ec43d8181024a05e20c0c12b021105e610482070a9e12b40e180170cd601242a1840304ca0a643598f93025a03245ab407b82120494160802b0fa2042409f87d907a60a8c372807b02ef12b4335416785660e3c143414f8c2626aa09ac1fd02120b0401587d10fb20e3c1e9814f0c56218c0cd8179030204d415d414f858200ac3e887d902720f4c084838f0b6607f4000813f027a154c0a7866b0c0a180498c910b056a276c8d1905d01aa15a20a7c139071e16cc0248143024202540939173038615d400384cb0a4614944ed900682870e3c1dd80491b7a094c10380e102860adc2ba81cd0875050e09c83bb083a0de43b782990c4d04fe3ec83d3021204f43398553025a1704778877e827b12b4084408587761f243b7808482731b943ba8626826b035400b411987422ce208ac1cd0c4d042600081ba820f473476a40f9983e0d3460c40df8566)) (q (ReplayFast.packedGroup 6 0x33c5c24101870a06443118b7715d22de45ba8b2f0ac209643d39223122d026e0b4809b15da2aec5b88ebf1715026e06d8623013503d65198301146103c61698aa315420f5c54b40eb95460c0455040e78212287206ac59f07c102ee83f80c881530b349a14053843a2a2a01ac0a9000202ec0548001163202a40028001151a2c941e387a70b1606440498b2112ca04142cf84f9009208bc1e5887511122b7c46088c3164e1a0c342868f11561fdc7ee848309361da486c8163006a1ca40298b1b02920e54285872f08d60fe2029c7f70ed2051406b8053223a0fcc2a840bb836e2c4a054c0a9017606dc0b640bb81520c045508b770152162448783ca8173024c3e840a9815202b60db8b4a81532a8c5d08b7906720352049c4af00910236561808d1741021659a8301166d012602080850b4a012409e8b8f01e2090c5c5404980922a540248b6b01e22d9c09b80a9010a16940498b010b7e4d84461935b15cd024e024813701260212024c0f1000202142d28049164a2c841e39366809302142d280f102022e840468b37173a14dc09b8049118a1fcc46388f711861fdc460889b1332039c55180ad128a4d0c05d8b7901ea22543f680b915b1039e07880850b4a039c0758b7912022dd2080c90101e70c045cd40f181321f3c05440db96ee0c045bc4099810a02640208b910082000458e8b8f130e2a6c0698b8c815b050c5514099800204dc04280f10152036c04283ad0002169404c80ad057a040a06dc001026e021406d80f1964e0ea40998b2281b7021400081370b4a01040b480ad074a040c0998ba113262a841e382291fb224940808c6b252a1e1404080db01e603c436886cb0ec61a5c2e44103974a0c045d140ad826e2c5c5b68b6b08362da204cd3070132040c5d18aa115e602b41ab409996da02645b441038a6e4d14460892524b62a9408a8af681d307ec59240c590122c62056c103022902a68c58085815206dc04240a980022ab40208abb01372b0c1808ac0810b06f40008041013603140428b13151a2c8458b8b1d06fe167c9b38b24810b03a402080a9010a2a6c5c580ad02790216054808516d60c045b44085821e167c042890102870f6457a4085810a043e2cf8a95021e2a7a054c37b020a0ee4983804104ba178c14f86bb03ea050c05484830686058c2df83071182230c466889b0fee3f7443f819f028e05bc0b08b8b12022e3a0b7cb6b23a60f220b0c16112022cdc10b833715b105864c88b75173a119c2518fe90e62076a054c5e30d760dec054414380822a5454d8a9f0b3e043e4808aa2818b026c08780c501d32cf40a18b470b3e24045a540c5a60e01041a180c51602039e5858901161d03161bd88bc81374c1c00080e901362c4c5468b17018a2b7c0128b24818b00042f183c10d764c8c593409b820a05bc04d86e10786120c14580e702c607d41838ae1151e2cb40128b36813705bc0738041051a167c9838171013616fc062839d02c22bd20b8d30715120894552416f8082178c1e083430d76086c0548b3d12de050c5488b4d167e2d2c13484670452230c964889b0fee3f7425f82f681534c1c0b78041068616fc99188c111862db45c889a1174a2dec44d87f71fba119c4d181a1033e1ee47f484a3015200d40a3868b0d2e1cc41fc416fa60e4c8c55240e981d2043a073c0e7167905a65838165961e0c0458640e980820d0c98385bf02ca03a45a18169153503a60208343260e16fc10d80e9169605b61808b4881d305a40748aa082d3233443f839902c2492c5d0416580820d0c0b2416795461404550416580822c3c5868501160d043e01580051559014e2cc805501ae1fdc7ee900d141203f413a84c7021e014c1ad851e82c30e144618fe5119903a61cc80e882a31f24293414b83ee25347bd414380822d0a0a0c3b3254104fe1c78422827b01045b1413b84c214fa09bd307018d00ae160802a80f3050403c4135877623b201ec29d007904c62c58876825f06b4454411d8b7e230c036c7f71fba01b2069d1d901a5046608e8a8080db043c07e405780ae0464036411da572359a08cc101122d036e2d280db0b7904562d2858708e904460e98f60820f0cec0e987da81d3167c29b85e6818b162c1124095855a0cc4185406d8b4a162c2de806d012902e6326833b0f421e8c3ae841f126e1a1c37a40618b1616942de88c30fee06140a393350172031446287f3118e23dc1d080e90662267c03082fd0f421fb43f487370e5a1d7c20f88b70d121bd207ac0f502da4c3204ac8c11fb2464446187f70b160e240c29335018a04c47ec81930f520ea40e280948207209c080cfd9124a13fc8c840fb86761be485687a081f3176c2df40dda60e167c5f9850117e103562c581e2819f47c43fb88c30a7a156c1aa40b1855a0cc416840a78a6a2d0a052c91712423f647e581a71fb21e9c0c981a9038a05c2046c537011902661d48132812b20248c880fb18d502361d0816f0b56155c97c407580ea418a03dc5b70ff900de1728282805b1c3477840018132000416082db005500363d683bb20760e4c06b800d06c21782006c39304ba035c02a82f504fe183401b80068003000400680a700820d0c972853716d221c45d0400f957614d45594001801a003c046807b001a14bc00782c10056130c255896d00023be437085b302be) (ReplayFast.packedGroup 6 0x245c385a30b160124002822f10ea13ac57580451681014e0788023009212bc2c58b9d00122e945bc880910ea02b456140458d06006a020c5990b160fcc08e4023802214bc078858b008a168c020805300460864119815b0b32130c05a80fd2099008e2c5852f09f24bd445c8ba10b32008c16e405381e2011402080cf0a6e150410c823300a601844de8735144633fc5724061820228ca029c10914522bac39d8cfe808301040298232808b03c4004895b1df2011403684dd0465014e2718537063e2da2022c0090a6e2e8a008c011001202e200dc0d72051004604080450b46014c2c585bd11863f74008801b016622fc0608a308037168c2c585bd118224945198b37257a16a410c8af48023168c2c585bd1186233443f88c1124a0024046806123a61744008801b043101865a58b37065a1742029c0450b462a8c2c48098808b01840228052810306fc04080a88167001410c839111fa1892040c3850b16001405e80450b4602042de868311861fdc7ee8945117e02cc518902901834af45794045808a08640048a351746478457b40bd8b1600141d980530b4616f446088c3124a1fdc4a28a33174202cc05f80c115ea2dac10c809b11a6084c47840a99546162403085a3013316f44618fdd117e2a82042c25d072209dc10986af07da0212046ca21069e287a042c1bb00f706541d9825d072240a41bc80d901a20ae40e5810b000d01e600080e880970d1490d401984ba0ecc450818304ba0ecc4509017042600640c7827a805707ec5ad4005809600ac002807916062c1c0208a8b161e49a458289bd15fe1fc45864079809600ac0b280048097012c015800500f2179454b8b79022e036c5bb82190e6a33fc574407980f2012c01581b7074e4d2c1e68a2680f300243ea404b8012014c03c8aa5001200ac0029269170e1624160810300962e8c5c88921137a22645bd81c116b901e6015800500db01b4004809900822a945b68a35018603e2036c0090b16161c5fa406180122a92029c0091749012e0048ba5164e4a745d140458012040a01ec25d0776041414f8483063a01ea011c8c307e601b2008cae3257a2a42004c011009200242604011837e00260048011009206dc022839101ae0974006827f0d06008c5568b250b4a0f1c444402380120044024804501ae012c1b0839107621eb412e8379055609e40e8827f0d060b4c0118aa115462a3c19883870e6a0b3a011c0110092002402281b701ae09741c8827f0d06012c029836107621eb41bc800d0c1a1c7c03c82ab04f20744353838500c216cc09c89c508ae057c0118373010a02341979287007a0924116408d870a0b4c054814507aa042439d82ce810b2cdc9ae8aae80c304344448b8e80a7167c075808509d60232025c3b101361b940ac4045808a1f3c0008adf164a2c841178b18808b00440db87cf008a0b4c2d285bf11863f7402580cd253a2e6a025c7cf0022012400481b7008a169416985bf118a1fcc46388f711861fdc4608fd9009616cc1d8810915ea2e744cc8ba116f22a8c0c2814522062d6c2a0864b01f6018456c8b37068a1de412d404b8f9e012c5768b8f171608bc5b8404b802206dc08680010022012400481b70f9e011407582d300a603542df80cd170a230457a808d17423f640428537080a2b64790901b23ae0442008c009017a0b6c004804b017a0044119859f072212842df88c3164a403454640bd80961f3c07a8001164a2b7c5908db7151902d608c8cde8097043c10c859f037600240088391017a1f3c05a82dd0096230c3fb80f317420e1c9b3900d01b903ce18080f301d502d62cf8009072202d415785bf11862e848068aa0816b002412e9099032a0e442f085b705820ec43d68301248e230c3fb82d301d604249a189450b320514059860d01361c7c03c80b4821f02f416980f10202043c5bb92b915e5043e4278735124233fc44c83cb15d1040657a92b916f101666c3817f07a6016205ec0bd01eb1f3c50c8a3301ea28ba066c58926c216fc0668af281eb08bc51340f387d62daa025c21905ba230c02580f30fee40341f58d5881e7303c1808c0c813709741c8902906c2279a025ca7f060229f2004c02b036e012c008802b04ce1f3c04d80f305a608cc2cf800502ce0e140b485bf11861fdc7ee9343034247c40a280b30012140427587b702a624145c140098b3e0b4c0b38999174200245bc40f38056001402580bd802203d4119409b80960044119802b000a1f3c029c0f3173900ae1698053005602f4586929d12421fac581402b80a600ac169809b155a171458c409b81362b042e28b7681374a74490889907962adc2d285be80a70b4c58783751585012e02587cf0136014c5858a8b15ba36dc0db8a1a80a7012c0db804b000a026c0808001078e1f3c0298a8924d22bac50c91e915ce2ba42d087d301de1b1c3ef88c110221a0c44d848480a7012c002809b02021f3c11780531b6e289a080c7cf15e22a7c08081b7145d04063e78cff0e6a2e6a04dc04b000a2bd45878aa3013606dc519409b832209641c18f43256e4afc072855f0b3e209c2418b8f244605fc59b404b8f9e0114087804b0b12040404d805282030004099409b808a043c02581150b12169404d81010c561aec148840c8267188c58c41158b8a2ba2087cb0b02d62c3a084caa31742))) (q (q (ReplayFast.packedGroup 6 0x1c0c4644037802e00dc0678095067602ca01bc1b702020cac0169227017900b61028013075a4bf43bb82010f92048415082530496181c1b3401980260eb41c8825d045a405c08f80ff0c6a40a4306809b00324502009c3d3002500a605980cf0176274407e4025835649e2009c017019e00940098141084a00a404a80b501fa02ec4e880b28053084c1d990a3023e026c011402581721f3c05e81b7004a04048fe891702be02d2012c017019d007e06780b501fa04a405d4015819a1a4c5904013802a007c1e88012803f0ecc9314013802a004c0114015853243b2009c01f0026005400b81250aca009490e9217095e009e79084ad004d00962b2812d0049009e08e85530276002c7e140258e0a12b404a8673005d00560db86bb0766097400a802711423ff413c860d0c92186411380e5020232bc05e401f803e0ae400380550045007e07081b70d760ecc00b83210646081414e829902c61d241bc88a10f5a000c3be80250596474400f9125005e0252012c0dd092a031a00fc36b0cde03f200bc3b310960e3c1598341009e051400f85950a2a057410880250532014439491ff229a00a401781270086005c071811b11421d0c01d4025803e165410981b7009e23840168514803f013c0a2834105660e3c42583b3004a084418e80370876007c0548a89205e1ca48cd8007027a425c0534037804a0814108804f028a0d041c7884b07661f2414c80510e5247fc38e914d00520dac3e8802f0306049c0218927006e19bc054902f15110146102821105660bac5f080de804b0d041d98a0b004a1f2404e402585660d040db804f00a23c2c01285811fc5014631a877b1e163f8a027c1b706820e3c42583b3009e01e431a863d05460484317805080f30e3c159804f06820bb438e90eb02860ecc20e8367027e021c905405185661dec31e8a0b04a6053a027c38f06820acc8ca8143036e212c2ca851502ba084410989ab0112184c1118299005b189c3e8802585660d04785838f076600940a1919505da43ac09f80890b2a109420e86d3043e1d0438684b10276154c873802d019201e2012c2b306823c2c0db838f076610ec0a28fe3131e05548cd804f008601443948025084a00a4386802e8053024c817807a804b0c7429085190cee118c09b401f85660d04785838f10960ecc15485150dfe084c05a808b027e02e40a28025205e1ca417580292336022411f87c7212e12c4257812d0aa6439c00f413f85660ecc0a1919505da43ac80380890e821072045c34105661bfc1c7884b076604fc05d809501661a4c326808b1f32046c6b24167868e0ba20b2c24f04aa0c3c24941618cc219720afc84f0165056e0db86f10fb103de07b9249087d056634980fc82a707bc7f6800682a302ec6db80b88293002403041478b9639e20a1c37100060ba209ec0a90e660262087c0fb01ee0402085c10b027a035419580b30672033c05c810f037a008c0a184af0175050e01180b5019603f42cb83810d26232487d80b7123e0d4c1cc814510a609bc07d81d1020a186c2b240cb81ae032a09ec0d50166018419c81398012033a09bc0c904a63b5403c41338b2e106a01ec03d026e03ec05c80b50ed2209c7ec8132826f04dc05d80b5004604e406a80b9016e1a0c349801b01f904e60d183bf037904de05a81a3037a02e42cb87690fee20c44918139018202cc45f80cf10d604da09cc0b501721da44138925016649b409bc7cf017904ce7a2804c807b04040db80b9016a1da441387f71062249443c8923007a04c62578022807b035405a8023017623244598bc101fa03ec34180d7237a033c026834f2356030401e80bc82071e6c0814001800230ba08ec00109cd002e000800a82330004755411580022ec2088c0011995043e0008fc6821b00047f0410b80023ee2084c0011881040e00088848203000455e40fd80022bba07dc001161103e60008d8281eb00046aa40f380021512078c0010a9103ae0008d3481d300045bf40e7800233e206ec0011871036e0008c5881b3000462b40d580022d12068c001198d033e0008b1e819b000468f40c780023482062c0011311030e0008b888183000459940bd80022e6205dc001172502e60008a9c816b00045cb40b380022e52056c00116a902a60008cda814f000466840998002336204ac00115a9024e0008cb6811f00045f7408d80022f8a040c001180d01ee0008bc280f3000464b406d80023572030c0011459015e0008cfc80a70004602404d80022dca024c001189101160008d62808300046c0402b8002361200cc6830d56013400c40238002031a00fc001017634ea008c5b302a1003e07680948013000400f40058852023a000c001002201242578011000a06dc0114005801200145908aad000a003c2c580c48023003c0158011000a0ac456f4011837e001410c859f001e002400880b30a5e14c429a80e716362c541ee8041162d00d61f6807a8057001407340238012001403c8b1280230014592400f800a2a32004c009164e0016011809301e2014c2c580230092004429780450b3212b400284c301fa230c295800907962dea002c049000a00240618061001e14d45c5936109d604c457686830036029a007c061022e00145ab8b53006a003c015805716760a4c572406180124cea022c0f100a649a40118b8116de) (ReplayFast.packedGroup 6 0x262021c4271ed500e6023800b1ec2117c22484551ec63d7c7ae80391eb6040c79b812d008613ec27e80731ed63d0485b873e8087002c7b0804708be3d8c01c8f5b0f3611547ae84491ebe18740328f47044226fc7ab81031e6e010c04f4065808e11547ae800b1ec2117c7b180391eb6040c79b804308923d7c30e88db1f12034c034806b00ca3d047ab8f1d024620a48bb82051c9101ce0058f6109f213f40394039825a00e4011407383723d0201cc04708e6117c7b184551eba11247af861d00163d840398221012e08f47ab807d09f213f401c806f1e8222b48be407d80163d842f8806b0c3a034c44788932072238c06f888111f2133c79b8f6905c21ae2039c473008e117c7b184491ebe187403988831f1201f401c80d300d201ac7a0830d1ead00e60058f6109f613f401c8f6a80fb011c2248f5f00163d8403e84f909fa3c9c7a0407d808e117c7b184491ebe1874069806900ca3d044898f1c80e7011c22f8f6308aa3d742f8800b1ec2037c44084cf09a63cdc7b482e11aad011e0058f61008e3d7c057811b1ec5011e8b981f91ece01cc0058f610b9618c47b180d11eba011c45884011eca1bcc05d84af014101be27c800b00fa3d847b1878f1ed61e6c7ad80a5019a14cc074802307e616640378f4109fa11247af406f80de0c440c48f190ce901f60058f61019a01f42278f5f09f63dac317809280fb02940058f61019a14cc27c80e900460fcc2cc807d0c5e03647a080c91eb6042c3cc8f6920f641d43e7831d01050366052800b1ec2033427e84471ebd03268af8311259e13b203ec00b1ec213e47b587e309f63d047af807d25810296764800b1ec2033429984f91ec61e3c3ca879b1ed63da47ad91551eae093c82c805d00462b4c01583f31eb9026645d90588127002c7b084fd1e8213e422f8f630166002c7b087950f363da48af8f5a8107092c894407180163d843079025099e03844578f8901a618742298f6280cf002c203808307ce118c3178f61225219b47b484d310ca221c83680d901c21e6427c84fd1eb638d401cc3111e810076301800b1ec219b489485d71ed613ec18d889120da03842678744801704147b1800b08ba3b242288f5d088a3d7c02f801d005700cc2f8884900461ffc23980dc803b002c0828f630166193405d84ab0045002e0058105003a093c82c8094803b04147b1800b1d9203248738f5e801701c47ad800b1eae08f48e6400b820a3d8c3298e190aa2002c7a0806f0a2e146428991211ebe3dac0528f5d08b222c47b48f6504fa1e242a98487013203d434d80f88017154c0058f5d08b23da42a884f90ca6386400e8f6b0a22121c09684b4803b04147b1861f060a1e24388876d121a21348e682210039002e0338551020a3d8c30f80711eb602942f88f5f064e01cc0fc8f6b22423d9c1828f030072154c267809301d6002c315847300560fc402288830daa0442049c0390be2023c04980bb003a1c2c4238f65207211dc1f8400b81d603d431584771eca1c2c00583450fad01c619581051ec601c47ae80a51ebe439c08e407180460cac08280471162122c7b2827d01fa047403880a1095e02d434980ba823b135c1268094820b0414764846102371c3411b4105820a3d7c22d80a71eba47ac011848904fa03f47b280b50d261c3405d40dda0720372088c6ed040504163868631089619cc3ec90e722e60f4c12540ff83a603f207bc149019d03ce0ac80ba81e31de419e40e380da19ec07340e1885203ca06fc42907d103762148f9a81b310a407840d388521052056c4390159034621b80ac819b14e405640c9886a02b2063c433015902be21880ac814f10bc05640a5885a02b204ec42b0159026e21e80ac81271944056408f8c9602b2046c3b502a5022e2d780f680430d94010404f8f92013a044c38f02cd021e2cb80a480431d340104063871a1e9c03188c8810b09741c883ad06f102064198dc880f7061c08c8f4e80f31024056402787660a8415182632236009a02cc6ad0069015600f8564805f014c0df87cf005e02ca029c15b026202ea028c1950b0602bc0da4049920e126a00bc04101fa040408b819501f6008c00b80850459010608b882080770f4c7c2402f8182018409c802f017900de23284e4805f02e43ad83a3009a16b43e189291fba213c05a402d8266034a006c00d0045009e1b6880e803f004c1d98345040a007c1b682b9054206ec90687c90396013c308401f802641c41a286fe80330f9400bc0590f9e1eb4082819520e20f4c1e880191ba6007c8bc8016803f0a5c18a4019853a43041924017875a0a8413b9150802704c400c801f036e02d4009805300820a4c06c4013803202f400b8929036e004c3a887852002012200bc01f016a005c7ee8027011a0e1c937808f00361a0c3da87350101009e1c8900d0169007e0db8013003202d43a88101007602ea00cc0130f961f243e787ad003200dc00b83ad07a2007c013825d202e49ec0438314804f0f4c016921d03da3e1c0138110805b0254096802e803f246430386012406007c04a4015802a034200cc345005a1f441a283ad002601441b686ff04c609941028019036e005c02a92a90242094c12586710cca1dcc30981f280ab18d4027824d0c2207cc4c7912280a308142b2928f0242094c027c7010fa100ee05c80fd017a)) (q (ReplayFast.packedGroup 6 0x352010c7cf01aa1f3c41e800d01d20424085849f0165007655c873301b50016002809501fe033a00ac02f00c204b401780290c0e181430086650cce17ac110803921ce12cc2398015003a011c2a984cf00423b947d080a71f3d00860138d9f0041009e7b98ed1014e3dc2010cfaf1dda017c0184015805e018430086070cce1994259902b002a181c302802101520014135812b1e0d008633280f2802b181c3338665096611cc01c90e70052181430185eb044200cc01386070cce199425984730072439c01486030bd6088400a8049007e075c420907d0aa6133c02140158cce19942598601005e0184303902b0072439c01486030042016402d801505de051401e405b80c20b2401e40599d96029c7b64049800a01241638ed9014e3e02024cf8f014e3b7a023c6010c063f0446c80a71dfd00e601486650cce172c4d840318062478c2fe4033815a14bc019809d09a63b346cf8ee0806700e40194043807e0fc201cc0391dde027477b4039818e02b47d840339f6e3efc0538efc805f19943338117097100a63329142804f00cc7c640258e6a0832010cf75014e3b4a00ec01d1dea3bec04e8eec803b00747da80c71f5d007605680a71f79006e05c801981d2033c93480b4801b02d42db87ad032a008c059800d0176056c3ec800b0172006428d807708de03040be80f7098616642cb8735109e0cc491e891d028a1fcc88184ef011e110a00cc0b5001a02ec0ad80b901d2052493480ce801b014c0b9400b801a02d400580fd003202ec010801b023202d407e80bb0d260304061807b0bba051c05987830a11006e349815b017227540304019801a1f3c05e80c1018600bc01c4017836e0522006c0b5009a00341c783410566052400981b7017203ec08087090db10036026800b016a030c067800d017a02cc39a801701f600640db80b90202043c7f483a50101006607d804d01fa018449987cf0175005e00680bd0f9e004c00680b3017a033c026800b01fa02d406185a70176008401485610032025448b8101068a3f6409a400d819e002c05a80c3001a02ca007c0cf01fa008c11081d31e420012006c0fd009a1cd4006870f11a603ec35d801300c202e405f8fe9123a247c42f8853020e007404a400d8e6a24a47ee8fe90171002e05a8391009a030c01187a7001a02f400580d7017206441c6800f0182004c07d870f074e24a44928fdd17821a0c13f82570fca028c16180ce801f008c05c80bd0b5224a47ee8bc10d06006c07d8231036e0402005c0610012030c00680bd019e1f44026800f0172002c06083a323ee02ca005c0b900460164059800b01f5003e030810101da327c059400d84ce030c02685a70f9e008400680610292033c00780190202005c05c4019876216dc0da8019004a02e2007c0b301821d8403083910046033c39a82ad0662003c0808195017202c43cf8837004a03a429780cd028a44042f0400d8f9e02ec0598391009a030c0ad80b90202009c0608119001a033c42788670d5100360ad81010742008c06b800d01f6043c363843f106a20e47ee885917821a0c13f90c704ae0a5404a402782b6040405c801301f6009c067834101561b62013c01301f6056c08089390171005e06780b50fa2009c00b4039a3060402010c0c300420132013d03d106a400c0594021804e02ec01c8047004202e405a8043017a1b0c0248fa301f9012601c80470042009c02183af032a0e440d6812f214608b466091a6808706543d68043016a01840a880fc804f00e402380b5017203dc012c0bb00c203ec07780b30b2e1b1c1c68fdf0d06169c011884f122e2474490889b114e3f2c91b814d08ca012407440218176058c08080b3016a008407d843f0d8e022c41a85591fba22fc07b40218176058c080806101da009405e8187050a00841338016804338dc01080b500c204040768187075602ec01180fd0d2623cc79586bb1046123403f82a5003a01d415186b306be009c7f1830d21d5011e2568022807300e406680b2808704bc0424039807202ec0ad84b8807301e490a81870972004c048810f0aa23cca019cedb014e3e2a013c095019e008c07e83b7004d00ae1d380ef21762144945402783a6001200ec345040a009a005c3a723ed00160058f6100723b24002809b018e02b47b18f5f1eba18c4386818a800b001405980391d92002c7b0805b00ba017c7a08f571ebe00747ad81131ec61e3c021401d80723b2402e8f5700be3d7c31f805b1e8202cc0058f610f321e4c7b484211ed500160158f63000a114c7ae400580723b24019800b1ec202cc0028f6b0f163da43c98f5b00563d8c03780391d92111c3868f5f099a00747ab82211119001601184ab00563d8c22980391d92011c7af806900563d8c059806f00163d847ae80330f4a019c0028f690cce409440084cf00c901a6110804700563d8c2298f5f00723b247ae870d00cd011e0158f63016601bc01c8ec900163d842208f5d008e3da443284d3110e019683680e0808f00ac7b1860300723b242208f5d006602cc037800b1ec2409426780e1116a201463881170292104a015c0b30072002c7b086410f361e3c7ad8f6b00ca011c059800b1ec21e3c7b587951ed200e4764802300563d7430783f320490196059800b1ec21e3c7b587951ed2190403780391ebe01c423140478442) (q (ReplayFast.packedGroup 4 0x2cc00680bb0c9a000c00080610026043401d4009812a03040058003029603ea001c007000a000c1d683b101f6040400480bc800700343e8800100c2003400580230b6612b4001400d800204c403040098bee0132003c1bd000b00040298060800300240678041020202e40268001001a02f405a80c122da02ca001c739002a19ca000c00d0faa00141a28001267a007c10280552552012c131817b02ea001c02786108003008c3ea87d1000a0d1410781490002002c2cc83b5098605fc6c389eb2462055c88189ed001e0dc43d787b100060c8c0b08164801f361c0bf85b5076a06542c1805108da005c003877302c2281a002c00f041e1f540308001032a00141f6800b004602f426185b50b3200d40268583006e03ea002c20f029200140008f210045003e10781490002006400d800f0129006e133801a8033006400dc02306ba03f200cc683041e01843ea80b9017e0e2400580bd1b0e013400f80fb0daa00aa00bd2610119000600080bb02b602e40a480188003006c00080170fa9000600e80010015007605a800d0216035407480b3104a0402000c0b50f9e042c0108027001a0004018838100520074535802e8063039c24f8056805f01b424f8044805300343e78021004e00041c0810b078a21e47ee87b70b1e038c55c40278f9e) (ReplayFast.packedGroup 3 0x202d405c800d017602cc0038003019e213c48b8fd90016165c1c687a70046001408080c5022a0184934802d01d202f44de84c3011e01342d78f4501f6004c06082ad06620e844368025034e06a412b852f02c60394008922a800700343e882c10172000405a838d0166008c0028101022a003405d806100060d1c06580fd11921a4c48b891d016e3f643f98145001203ec00980c1009a0e842d781a7010e133c39984ad0276023c17e4009801a02ec1d2806305f60aac0e880888007002c2d980b3001a02ec04a864d000600241a080f08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30485 : (runProg 6 (evenMask 217) (s30485,get4 s30485 0) p30485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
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
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h103 h104 h124 h126 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u104 (R u80 Z2481 80) 104) 128)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z960,(R (R Z4640 u103 103) u124 124),Z960,Z960⟩,⟨Z1761,(R Z5177 u78 78),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z6252,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z139,Z3620,Z139,Z139⟩,⟨Z1146,(R (R Z4901 u124 124) u126 126),Z1146,Z1146⟩,⟨(R u104 Z1954 104),Z5345,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2731,Z6528,Z2731,Z2731⟩⟩,⟨⟨Z331,Z3843,Z331,Z331⟩,⟨Z1375,(R (R Z4970 u12 12) u76 76),Z1375,Z1375⟩,⟨Z2203,(R (R Z5584 u124 124) u126 126),Z2203,Z2203⟩,⟨(R u128 Z2871 128),Z6925,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z558,(R (R Z4093 u12 12) u76 76),Z558,Z558⟩,⟨(R u29 Z1504 29),(R (R Z5038 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2326 109),(R Z5865 u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3048 u124 124),(R (R Z7634 u24 24) u88 88),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3424,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R (R Z4740 u12 12) u76 76),Z989,Z989⟩,⟨(R Z1813 u103 103),(R Z5206 u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),Z6362,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3704,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1196 u88 88),(R (R (R (R Z4918 u12 12) u76 76) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z5391 u103 103),Z1996,Z1996⟩,⟨Z2759,Z6632,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z384 80),Z3878,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1408,(R (R Z4987 u12 12) u76 76),Z1408,Z1408⟩,⟨Z2235,(R Z5646 u112 112),Z2235,Z2235⟩,⟨(R u113 Z2933 113),(R (R Z7107 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4117 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R (R (R (R Z5054 u12 12) u76 76) u124 124) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2384 45),(R (R Z5984 u24 24) u88 88),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R Z3077 u64 64),Z7700,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1025,(R (R Z4765 u78 78) u124 124),Z1025,Z1025⟩,⟨Z1847,(R Z5253 u112 112),Z1847,Z1847⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨Z262,Z3758,Z262,Z262⟩,⟨Z1307,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1307,Z1307⟩,⟨Z2107,(R Z5426 u112 112),Z2107,Z2107⟩,⟨Z2794,Z6696,Z2794,Z2794⟩⟩,⟨⟨(R u65 Z452 65),Z4012,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1440,(R (R Z5005 u12 12) u76 76),Z1440,Z1440⟩,⟨Z2259,(R Z5772 u126 126),Z2259,Z2259⟩,⟨Z2982,(R (R Z7308 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4288,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5081 u78 78),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z6054 u24 24) u88 88),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R Z3233 u64 64),Z7788,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3570,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1077 93),Z4813,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1864,Z5314,Z1864,Z1864⟩,⟨Z2661,(R (R Z6476 u24 24) u88 88),Z2661,Z2661⟩⟩,⟨⟨(R Z298 u78 78),Z3797,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1349,(R (R Z4954 u12 12) u76 76),Z1349,Z1349⟩,⟨Z2165,(R Z5507 u124 124),Z2165,Z2165⟩,⟨Z2822,Z6830,Z2822,Z2822⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R (R Z4066 u12 12) u76 76),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1487 93),(R (R Z5022 u12 12) u76 76),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2305 45),(R Z5827 u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3009,(R (R Z7505 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z924,Z4374,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z6186 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3373,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z969,(R Z4684 u124 124),Z969,Z969⟩,⟨Z1770,(R (R (R Z5185 u78 78) u112 112) u126 126),Z1770,Z1770⟩,⟨(R u113 Z2553 113),Z6268,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3639,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1164,(R (R (R Z4906 u12 12) u76 76) u78 78),Z1164,Z1164⟩,⟨(R u104 Z1962 104),Z5353,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2738,Z6552,Z2738,Z2738⟩⟩,⟨⟨Z343,Z3854,Z343,Z343⟩,⟨Z1382,(R (R (R Z4974 u12 12) u76 76) u112 112),Z1382,Z1382⟩,⟨Z2209,Z5589,Z2209,Z2209⟩,⟨(R u104 Z2878 104),(R (R Z6975 u24 24) u88 88),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R Z562 u76 76),(R (R (R Z4101 u12 12) u76 76) u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1508 29),(R (R (R Z5042 u12 12) u76 76) u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2332 45),(R Z5871 u126 126),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,(R (R Z7641 u24 24) u88 88),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z997,(R (R Z4744 u12 12) u76 76),Z997,Z997⟩,⟨Z1818,Z5222,Z1818,Z1818⟩,⟨(R u49 Z2590 49),Z6392,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1200,(R (R Z4922 u12 12) u76 76),Z1200,Z1200⟩,⟨(R Z2002 u40 40),Z5397,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2772,Z6644,Z2772,Z2772⟩⟩,⟨⟨(R u104 Z392 104),Z3882,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1412,(R (R Z4991 u12 12) u76 76),Z1412,Z1412⟩,⟨Z2239,Z5671,Z2239,Z2239⟩,⟨Z2946,(R (R Z7112 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R Z748 u16 16),(R Z4156 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1569 29),(R Z5059 u78 78),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2394 45),Z6004,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7730,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,Z4772,Z1035,Z1035⟩,⟨(R u104 Z1851 104),(R (R Z5287 u103 103) u112 112),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2644,Z6444,Z2644,Z2644⟩⟩,⟨⟨Z267,Z3762,Z267,Z267⟩,⟨Z1323,(R (R Z4938 u12 12) u76 76),Z1323,Z1323⟩,⟨(R u109 Z2121 109),(R Z5452 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2801,(R (R Z6794 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z466,Z4028,Z466,Z466⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5009 u12 12) u76 76) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R Z2268 u12 12),(R Z5779 u112 112),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7334 u24 24) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4306 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5090 u78 78),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6066,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3581,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1105,(R Z4824 u126 126),Z1105,Z1105⟩,⟨(R u45 Z1885 45),(R Z5325 u126 126),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2673,(R (R Z6484 u24 24) u88 88),Z2673,Z2673⟩⟩,⟨⟨Z307,Z3811,Z307,Z307⟩,⟨Z1354,(R (R (R Z4958 u12 12) u76 76) u103 103),Z1354,Z1354⟩,⟨Z2178,Z5520,Z2178,Z2178⟩,⟨(R Z2836 u103 103),Z6841,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z528,(R (R Z4072 u12 12) u76 76),Z528,Z528⟩,⟨(R u93 Z1491 93),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2314 109),(R (R Z5837 u103 103) u126 126),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3017,(R (R Z7509 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z929,Z4442,Z929,Z929⟩,⟨Z1733,(R (R Z5136 u78 78) u126 126),Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6196,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3393,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,(R (R Z4722 u124 124) u126 126),Z979,Z979⟩,⟨Z1786,(R Z5189 u78 78),Z1786,Z1786⟩,⟨(R u113 Z2557 113),Z6278,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3647,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1172 u24 24),(R (R (R Z4910 u12 12) u76 76) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1967,(R Z5374 u103 103),Z1967,Z1967⟩,⟨Z2748,Z6562,Z2748,Z2748⟩⟩,⟨⟨(R Z350 u103 103),Z3861,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1396,(R (R Z4978 u12 12) u76 76),Z1396,Z1396⟩,⟨Z2221,Z5611,Z2221,Z2221⟩,⟨(R u49 Z2895 49),Z7020,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4105 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2336 45),Z5947,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3061,(R (R Z7667 u24 24) u88 88),Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3458,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1004,(R (R (R Z4748 u12 12) u76 76) u124 124),Z1004,Z1004⟩,⟨Z1826,(R Z5232 u124 124),Z1826,Z1826⟩,⟨(R u113 Z2604 113),Z6408,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3726,Z244,Z244⟩,⟨Z1278,(R (R Z4926 u12 12) u76 76),Z1278,Z1278⟩,⟨(R u104 Z2075 104),(R Z5406 u126 126),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2781 u126 126),Z6660,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z3898 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1417,(R (R Z4995 u12 12) u76 76),Z1417,Z1417⟩,⟨Z2243,(R Z5695 u124 124),Z2243,Z2243⟩,⟨Z2953,Z7133,Z2953,Z2953⟩⟩,⟨⟨(R u80 Z758 80),Z4240,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1583 93),(R (R Z5068 u78 78) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),Z6020,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7738,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1039,Z4786,Z1039,Z1039⟩,⟨(R u104 Z1855 104),(R Z5295 u124 124),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2648,(R (R Z6456 u24 24) u88 88),Z2648,Z2648⟩⟩,⟨⟨Z283,Z3767,Z283,Z283⟩,⟨Z1330,(R (R (R Z4944 u12 12) u76 76) u103 103),Z1330,Z1330⟩,⟨Z2146,(R Z5489 u112 112),Z2146,Z2146⟩,⟨Z2805,Z6801,Z2805,Z2805⟩⟩,⟨⟨(R Z483 u12 12),(R (R (R Z4050 u12 12) u76 76) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1471 29),(R (R Z5014 u12 12) u76 76),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2293 u76 76) u112 112) u124 124),(R Z5800 u126 126),(R (R (R Z2293 u76 76) u112 112) u124 124),(R (R (R Z2293 u76 76) u112 112) u124 124)⟩,⟨Z2999,(R (R Z7339 u24 24) u88 88),Z2999,Z2999⟩⟩,⟨⟨Z883,Z4332,Z883,Z883⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5101 u78 78),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2509 113),Z6094,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u128 (R (R (R Z3311 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3595,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1119 u24 24),(R Z4866 u126 126),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1920 u103 103),Z5333,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2678 u124 124),Z6500,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z314,Z3823,Z314,Z314⟩,⟨Z1358,(R (R Z4962 u12 12) u76 76),Z1358,Z1358⟩,⟨Z2185,(R Z5530 u126 126),Z2185,Z2185⟩,⟨Z2840,Z6849,Z2840,Z2840⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4078 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2318 109),(R (R Z5844 u112 112) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3038,Z7526,Z3038,Z3038⟩⟩,⟨⟨Z933,Z4488,Z933,Z933⟩,⟨Z1737,(R (R Z5162 u78 78) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6224,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z984,(R (R Z4736 u12 12) u76 76),Z984,Z984⟩,⟨Z1799,Z5193,Z1799,Z1799⟩,⟨(R u49 Z2576 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z179,Z3677,Z179,Z179⟩,⟨Z1187,(R (R (R Z4914 u12 12) u76 76) u78 78),Z1187,Z1187⟩,⟨Z1989,(R Z5379 u124 124),Z1989,Z1989⟩,⟨Z2752,Z6580,Z2752,Z2752⟩⟩,⟨⟨Z354,Z3874,Z354,Z354⟩,⟨Z1403,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1403,Z1403⟩,⟨Z2225,(R Z5633 u112 112),Z2225,Z2225⟩,⟨(R u49 Z2908 49),(R (R Z7041 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4113 u12 12) u76 76) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R (R Z5050 u12 12) u76 76) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5968,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3068,(R (R Z7673 u24 24) u88 88),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3464,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1018,(R Z4753 u78 78),Z1018,Z1018⟩,⟨Z1833,(R Z5242 u112 112),Z1833,Z1833⟩,⟨(R u113 Z2614 113),Z6424,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z255,Z3735,Z255,Z255⟩,⟨(R u93 Z1292 93),(R (R Z4930 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u104 (R Z2081 u103 103) 104) u112 112),(R Z5411 u112 112),(R (R u104 (R Z2081 u103 103) 104) u112 112),(R (R u104 (R Z2081 u103 103) 104) u112 112)⟩,⟨(R Z2786 u126 126),Z6680,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),Z3992,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1426,(R (R Z5001 u12 12) u76 76),Z1426,Z1426⟩,⟨Z2250,(R Z5731 u103 103),Z2250,Z2250⟩,⟨Z2962,(R (R Z7235 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z4273,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u93 Z1593 93),(R Z5072 u78 78),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6036,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3182 u64 64),Z7760,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1044 29),(R Z4797 u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1859,(R (R Z5304 u112 112) u124 124),Z1859,Z1859⟩,⟨Z2652,(R (R Z6468 u24 24) u88 88),Z2652,Z2652⟩⟩,⟨⟨Z292,Z3774,Z292,Z292⟩,⟨Z1343,(R (R (R Z4950 u12 12) u76 76) u126 126),Z1343,Z1343⟩,⟨Z2156,(R (R Z5500 u112 112) u124 124),Z2156,Z2156⟩,⟨Z2815,(R (R Z6818 u24 24) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4061 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1483 29),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2299 45),(R Z5812 u126 126),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3005,Z7494,Z3005,Z3005⟩⟩,⟨⟨Z920,Z4344,Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5112 u78 78) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2513 113),Z6142,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R u128 (R (R (R Z3316 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3615,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1142 u88 88),(R Z4887 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1945 u40 40),Z5339,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2708 113),Z6518,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z321,Z3830,Z321,Z321⟩,⟨Z1368,(R (R Z4966 u12 12) u76 76),Z1368,Z1368⟩,⟨Z2189,(R Z5567 u112 112),Z2189,Z2189⟩,⟨(R (R (R Z2865 u24 24) u40 40) u64 64),Z6863,(R (R (R Z2865 u24 24) u40 40) u64 64),(R (R (R Z2865 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z554,(R (R Z4088 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1499 93),(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2322 109),(R Z5852 u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,(R (R Z7571 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z953,Z4596,Z953,Z953⟩,⟨Z1752,(R (R (R Z5167 u78 78) u103 103) u112 112),Z1752,Z1752⟩,⟨(R u49 Z2529 49),Z6242,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z962,Z4660,Z962,Z962⟩,⟨Z1762,(R (R Z5181 u78 78) u126 126),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z6256,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z141,Z3632,Z141,Z141⟩,⟨(R Z1147 u88 88),(R Z4903 u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1956,(R Z5347 u112 112),Z1956,Z1956⟩,⟨Z2734,Z6536,Z2734,Z2734⟩⟩,⟨⟨Z332,Z3848,Z332,Z332⟩,⟨Z1376,(R (R (R Z4971 u12 12) u76 76) u103 103),Z1376,Z1376⟩,⟨Z2204,(R Z5585 u124 124),Z2204,Z2204⟩,⟨(R u104 Z2872 104),(R (R Z6947 u24 24) u88 88),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4094 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1505 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z5866 u112 112) u124 124) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3049 u124 124),(R (R Z7636 u24 24) u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3427,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z991,(R (R Z4741 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1814 u103 103),(R Z5214 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),Z6366,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R Z191 u76 76),Z3706,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R (R (R (R Z4919 u12 12) u76 76) u78 78) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1998 u40 40),(R (R Z5392 u103 103) u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2763,Z6636,Z2763,Z2763⟩⟩,⟨⟨(R u104 Z386 104),Z3879,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1409,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1409,Z1409⟩,⟨Z2236,(R Z5651 u124 124),Z2236,Z2236⟩,⟨(R u113 Z2934 113),(R (R Z7108 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z724,(R Z4126 u78 78),Z724,Z724⟩,⟨(R u29 Z1566 29),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),Z5988,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3078 u64 64),Z7712,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,(R (R Z4766 u78 78) u126 126),Z1029,Z1029⟩,⟨Z1848,(R Z5283 u126 126),Z1848,Z1848⟩,⟨Z2633,Z6436,Z2633,Z2633⟩⟩,⟨⟨Z263,Z3759,Z263,Z263⟩,⟨Z1317,(R (R (R Z4935 u12 12) u76 76) u126 126),Z1317,Z1317⟩,⟨(R u109 Z2110 109),Z5430,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2795,Z6702,Z2795,Z2795⟩⟩,⟨⟨Z455,Z4016,Z455,Z455⟩,⟨Z1441,(R (R Z5006 u12 12) u76 76),Z1441,Z1441⟩,⟨Z2263,(R Z5776 u124 124),Z2263,Z2263⟩,⟨Z2992,(R (R Z7320 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4293 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5083 u78 78) u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R Z6056 u24 24) u88 88),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨(R Z3234 u64 64),Z7820,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1082 93),Z4814,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1868,Z5320,Z1868,Z1868⟩,⟨Z2664,(R (R Z6478 u24 24) u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z299 u78 78),Z3799,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1350,(R (R Z4955 u12 12) u76 76),Z1350,Z1350⟩,⟨Z2174,(R Z5508 u126 126),Z2174,Z2174⟩,⟨Z2828,Z6832,Z2828,Z2828⟩⟩,⟨⟨Z512,(R (R Z4068 u12 12) u76 76),Z512,Z512⟩,⟨(R u93 Z1488 93),(R (R Z5023 u12 12) u76 76),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2306 45),(R (R (R Z5829 u103 103) u112 112) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,(R (R Z7506 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z925,Z4396,Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5122 u78 78) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6188 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3382,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z970,(R Z4706 u112 112),Z970,Z970⟩,⟨Z1782,(R (R Z5186 u78 78) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2554 113),Z6270,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3641,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1167,(R (R (R Z4907 u12 12) u76 76) u78 78),Z1167,Z1167⟩,⟨(R u104 Z1963 104),(R Z5358 u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2742,Z6554,Z2742,Z2742⟩⟩,⟨⟨Z347,Z3855,Z347,Z347⟩,⟨Z1383,(R (R Z4975 u12 12) u76 76),Z1383,Z1383⟩,⟨Z2211,(R Z5590 u103 103),Z2211,Z2211⟩,⟨(R u128 (R u104 Z2880 104) 128),Z6986,(R u128 (R u104 Z2880 104) 128),(R u128 (R u104 Z2880 104) 128)⟩⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4102 u12 12) u76 76) u112 112),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1509 29),(R (R Z5043 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2333 45),Z5879,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3055,(R (R Z7645 u24 24) u88 88),Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z35,Z3454,Z35,Z35⟩,⟨Z998,(R (R Z4745 u12 12) u76 76),Z998,Z998⟩,⟨Z1820,Z5223,Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6396,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1254,(R (R Z4923 u12 12) u76 76),Z1254,Z1254⟩,⟨(R u104 Z2068 104),(R Z5398 u112 112),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2773,Z6646,Z2773,Z2773⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3884,(R u104 (R u80 Z394 80) 104),(R u104 (R u80 Z394 80) 104)⟩,⟨Z1413,(R (R Z4992 u12 12) u76 76),Z1413,Z1413⟩,⟨Z2240,(R (R Z5685 u103 103) u126 126),Z2240,Z2240⟩,⟨Z2947,(R (R Z7113 u24 24) u88 88),Z2947,Z2947⟩⟩,⟨⟨Z750,(R (R Z4172 u78 78) u112 112),Z750,Z750⟩,⟨(R u93 Z1580 93),(R Z5061 u78 78),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6008,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7734,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R Z4781 u124 124),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,(R (R Z5289 u103 103) u124 124),Z1852,Z1852⟩,⟨Z2645,(R (R Z6450 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨Z270,Z3763,Z270,Z270⟩,⟨Z1327,(R (R Z4939 u12 12) u76 76),Z1327,Z1327⟩,⟨(R u109 Z2122 109),(R Z5476 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2802,Z6795,Z2802,Z2802⟩⟩,⟨⟨Z476,Z4036,Z476,Z476⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R (R Z5010 u12 12) u76 76) u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨Z2270,(R (R Z5780 u112 112) u124 124),Z2270,Z2270⟩,⟨(R Z2996 u124 124),(R (R Z7336 u24 24) u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4310,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5097 u78 78) u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6074,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3585,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z4831,Z1114,Z1114⟩,⟨(R u45 Z1886 45),Z5326,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2675 u124 124),(R (R Z6486 u24 24) u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z308,Z3813,Z308,Z308⟩,⟨Z1355,(R (R Z4959 u12 12) u76 76),Z1355,Z1355⟩,⟨Z2182,(R Z5524 u103 103),Z2182,Z2182⟩,⟨(R Z2837 u103 103),Z6842,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z529,(R (R Z4073 u12 12) u76 76),Z529,Z529⟩,⟨(R u93 Z1492 93),(R (R (R Z5027 u12 12) u76 76) u126 126),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2315 109),(R Z5840 u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3018,(R (R Z7510 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z930,Z4444,Z930,Z930⟩,⟨Z1734,(R Z5137 u78 78),Z1734,Z1734⟩,⟨Z2522,Z6200,Z2522,Z2522⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R (R (R Z4733 u12 12) u76 76) u78 78),Z980,Z980⟩,⟨Z1788,(R (R (R Z5190 u78 78) u124 124) u126 126),Z1788,Z1788⟩,⟨(R u113 Z2558 113),Z6280,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z167 u12 12),Z3649,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1173 u24 24),(R (R (R Z4911 u12 12) u76 76) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1969,Z5375,Z1969,Z1969⟩,⟨Z2749,Z6564,Z2749,Z2749⟩⟩,⟨⟨(R Z351 u103 103),Z3866,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1400,(R (R Z4980 u12 12) u76 76),Z1400,Z1400⟩,⟨Z2222,(R Z5614 u124 124),Z2222,Z2222⟩,⟨(R u49 Z2901 49),Z7024,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),(R (R (R Z5047 u12 12) u76 76) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2337 45),Z5956,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3062,(R (R Z7668 u24 24) u88 88),Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3460,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,(R (R (R Z4749 u12 12) u76 76) u126 126),Z1005,Z1005⟩,⟨Z1827,(R Z5233 u126 126),Z1827,Z1827⟩,⟨(R u113 Z2605 113),Z6412,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3729,Z247,Z247⟩,⟨(R u93 Z1281 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R (R u104 (R Z2077 u103 103) 104) u112 112),(R Z5408 u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112),(R (R u104 (R Z2077 u103 103) 104) u112 112)⟩,⟨(R Z2782 u126 126),Z6664,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z3946,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,(R (R (R Z4997 u12 12) u76 76) u112 112),Z1420,Z1420⟩,⟨Z2245,(R Z5696 u126 126),Z2245,Z2245⟩,⟨Z2958,Z7138,Z2958,Z2958⟩⟩,⟨⟨(R u80 Z759 80),Z4254,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1590 93),(R Z5069 u78 78),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6024,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3179 u64 64),Z7748,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1040 u88 88),(R Z4791 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1856 104),(R Z5296 u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2649,(R (R Z6458 u24 24) u88 88),Z2649,Z2649⟩⟩,⟨⟨Z285,Z3769,Z285,Z285⟩,⟨Z1335,(R (R Z4945 u12 12) u76 76),Z1335,Z1335⟩,⟨Z2150,(R Z5492 u126 126),Z2150,Z2150⟩,⟨Z2806,Z6803,Z2806,Z2806⟩⟩,⟨⟨Z495,(R (R (R Z4051 u12 12) u76 76) u78 78),Z495,Z495⟩,⟨(R u29 Z1474 29),(R (R Z5015 u12 12) u76 76),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z5807 u112 112),(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩,⟨Z3000,(R (R Z7340 u24 24) u88 88),Z3000,Z3000⟩⟩,⟨⟨Z894,Z4334,Z894,Z894⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5102 u78 78),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2510 113),Z6114,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3596,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,(R Z4874 u126 126),Z1128,Z1128⟩,⟨Z1924,(R Z5335 u112 112),Z1924,Z1924⟩,⟨(R Z2679 u124 124),Z6508,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z317,Z3826,Z317,Z317⟩,⟨Z1359,(R (R (R Z4963 u12 12) u76 76) u124 124),Z1359,Z1359⟩,⟨Z2186,Z5531,Z2186,Z2186⟩,⟨Z2841,Z6850,Z2841,Z2841⟩⟩,⟨⟨Z538,(R (R Z4081 u12 12) u76 76),Z538,Z538⟩,⟨(R u93 Z1496 93),(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2319 109),(R (R Z5845 u112 112) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3041,Z7534,Z3041,Z3041⟩⟩,⟨⟨Z934,Z4528,Z934,Z934⟩,⟨Z1749,(R (R Z5163 u78 78) u126 126),Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6228,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z4737 u12 12) u76 76),Z985,Z985⟩,⟨Z1800,Z5198,Z1800,Z1800⟩,⟨(R u49 Z2577 49),(R (R Z6355 u24 24) u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z183,Z3680,Z183,Z183⟩,⟨Z1191,(R (R (R Z4915 u12 12) u76 76) u78 78),Z1191,Z1191⟩,⟨Z1990,(R Z5380 u126 126),Z1990,Z1990⟩,⟨Z2754,Z6592,Z2754,Z2754⟩⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z3875,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1404,(R (R Z4984 u12 12) u76 76),Z1404,Z1404⟩,⟨Z2230,(R Z5640 u124 124),Z2230,Z2230⟩,⟨Z2916,(R (R Z7056 u24 24) u88 88),Z2916,Z2916⟩⟩,⟨⟨(R Z692 u16 16),(R (R (R Z4114 u12 12) u76 76) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),Z5976,(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩,⟨Z3072,(R (R Z7676 u24 24) u88 88),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1019,(R Z4756 u78 78),Z1019,Z1019⟩,⟨Z1834,(R Z5244 u124 124),Z1834,Z1834⟩,⟨(R u113 Z2615 113),Z6426,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z256,Z3737,Z256,Z256⟩,⟨(R u93 Z1293 93),(R (R Z4931 u12 12) u76 76),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2084 45),(R (R Z5415 u124 124) u126 126),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2787,Z6690,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z3996,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1428,(R (R Z5002 u12 12) u76 76),Z1428,Z1428⟩,⟨Z2253,(R Z5756 u112 112),Z2253,Z2253⟩,⟨Z2965,Z7245,Z2965,Z2965⟩⟩,⟨⟨(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),Z4274,(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z825 u76 76) u78 78) 80) u112 112)⟩,⟨(R u93 Z1594 93),(R Z5073 u78 78),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6038,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3183,Z7776,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3542,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1065,Z4801,Z1065,Z1065⟩,⟨(R u104 Z1861 104),(R (R Z5310 u124 124) u126 126),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2653,(R (R Z6470 u24 24) u88 88),Z2653,Z2653⟩⟩,⟨⟨(R Z294 u78 78),Z3793,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1345,(R (R Z4951 u12 12) u76 76),Z1345,Z1345⟩,⟨Z2157,(R (R Z5501 u112 112) u126 126),Z2157,Z2157⟩,⟨Z2817,(R (R Z6822 u24 24) u88 88),Z2817,Z2817⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z4062 u12 12) u76 76),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u93 Z1484 93),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2302 45),(R Z5816 u126 126),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3006,(R (R Z7501 u24 24) u88 88),Z3006,Z3006⟩⟩,⟨⟨Z921,Z4356,Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5113 u78 78) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2514 113),Z6172,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3616,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u88 88),(R (R Z4896 u112 112) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1948 u40 40),Z5340,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2714 113),Z6520,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z323,Z3833,Z323,Z323⟩,⟨Z1369,(R (R Z4967 u12 12) u76 76),Z1369,Z1369⟩,⟨Z2197,(R Z5569 u124 124),Z2197,Z2197⟩,⟨Z2867,Z6864,Z2867,Z2867⟩⟩,⟨⟨Z555,(R (R (R Z4089 u12 12) u76 76) u103 103),Z555,Z555⟩,⟨(R u29 Z1501 29),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2323 109),(R (R Z5860 u124 124) u126 126),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,(R (R Z7572 u24 24) u88 88),Z3045,Z3045⟩⟩,⟨⟨Z954,(R Z4612 u124 124),Z954,Z954⟩,⟨Z1755,(R (R (R Z5170 u78 78) u103 103) u126 126),Z1755,Z1755⟩,⟨(R u49 Z2530 49),Z6244,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R Z4662 u124 124),Z967,Z967⟩,⟨Z1763,(R (R Z5183 u78 78) u112 112),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z6258,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z147,Z3633,Z147,Z147⟩,⟨Z1148,(R (R (R Z4904 u12 12) u76 76) u78 78),Z1148,Z1148⟩,⟨Z1957,(R Z5350 u126 126),Z1957,Z1957⟩,⟨Z2736,Z6544,Z2736,Z2736⟩⟩,⟨⟨Z334,Z3849,Z334,Z334⟩,⟨Z1380,(R (R Z4972 u12 12) u76 76),Z1380,Z1380⟩,⟨Z2205,(R Z5586 u126 126),Z2205,Z2205⟩,⟨(R u128 (R u104 Z2874 104) 128),(R (R Z6971 u24 24) u88 88),(R u128 (R u104 Z2874 104) 128),(R u128 (R u104 Z2874 104) 128)⟩⟩,⟨⟨(R Z560 u76 76),(R (R Z4096 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1506 29),(R (R (R Z5040 u12 12) u76 76) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2330 45),(R (R Z5867 u112 112) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3050 u124 124),(R (R Z7637 u24 24) u88 88),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3430,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z992,(R (R Z4742 u12 12) u76 76),Z992,Z992⟩,⟨Z1815,(R Z5220 u126 126),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6368,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z192 u76 76),Z3708,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1198 u88 88),(R (R (R Z4920 u12 12) u76 76) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1999 u40 40),(R Z5393 u103 103),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2764,Z6638,Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3880,(R u104 (R u80 Z388 80) 104),(R u104 (R u80 Z388 80) 104)⟩,⟨Z1410,(R (R (R Z4989 u12 12) u76 76) u126 126),Z1410,Z1410⟩,⟨Z2237,(R Z5652 u126 126),Z2237,Z2237⟩,⟨(R u113 Z2939 113),(R (R Z7109 u24 24) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4130 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),(R (R (R Z5056 u12 12) u76 76) u126 126),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z5992,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3105,Z7715,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1030,(R Z4767 u78 78),Z1030,Z1030⟩,⟨(R u104 Z1849 104),(R Z5285 u103 103),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2639,Z6440,Z2639,Z2639⟩⟩,⟨⟨Z264,Z3760,Z264,Z264⟩,⟨Z1321,(R (R Z4936 u12 12) u76 76),Z1321,Z1321⟩,⟨(R u109 Z2115 109),Z5436,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2796,Z6704,Z2796,Z2796⟩⟩,⟨⟨Z459,(R Z4020 u103 103),Z459,Z459⟩,⟨Z1444,(R (R (R Z5007 u12 12) u76 76) u112 112),Z1444,Z1444⟩,⟨(R Z2264 u12 12),(R Z5777 u126 126),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7332 u24 24) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4296 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5084 u78 78),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6058,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3235 u64 64),Z7830,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3575,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1083 93),Z4819,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1871,Z5323,Z1871,Z1871⟩,⟨Z2667,(R (R Z6480 u24 24) u88 88),Z2667,Z2667⟩⟩,⟨⟨Z300,Z3800,Z300,Z300⟩,⟨Z1352,(R (R Z4956 u12 12) u76 76),Z1352,Z1352⟩,⟨Z2176,Z5509,Z2176,Z2176⟩,⟨Z2831,Z6834,Z2831,Z2831⟩⟩,⟨⟨Z524,(R (R Z4069 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1489 93),(R (R (R Z5024 u12 12) u76 76) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2312 45),(R (R (R Z5830 u103 103) u112 112) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3012,(R (R Z7507 u24 24) u88 88),Z3012,Z3012⟩⟩,⟨⟨Z926,Z4408,Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5125 u78 78) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2519 113),Z6192,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z971,(R Z4708 u112 112),Z971,Z971⟩,⟨Z1783,(R (R Z5187 u78 78) u124 124),Z1783,Z1783⟩,⟨(R u113 Z2555 113),Z6272,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z164,Z3642,Z164,Z164⟩,⟨(R Z1169 u24 24),(R (R (R Z4908 u12 12) u76 76) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u104 Z1964 104),(R Z5360 u124 124),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z2743,Z6556,Z2743,Z2743⟩⟩,⟨⟨(R Z348 u103 103),Z3857,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1394,(R (R (R Z4976 u12 12) u76 76) u124 124),Z1394,Z1394⟩,⟨Z2212,Z5592,Z2212,Z2212⟩,⟨(R u128 (R u104 Z2883 104) 128),Z6989,(R u128 (R u104 Z2883 104) 128),(R u128 (R u104 Z2883 104) 128)⟩⟩,⟨⟨Z564,(R (R (R Z4103 u12 12) u76 76) u112 112),Z564,Z564⟩,⟨(R u29 Z1510 29),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2334 45),(R (R Z5907 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3056,(R (R Z7653 u24 24) u88 88),Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3455,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z999,(R (R (R Z4746 u12 12) u76 76) u112 112),Z999,Z999⟩,⟨Z1821,Z5228,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),(R (R Z4924 u12 12) u76 76),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2069 104),(R Z5400 u124 124),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2776,Z6648,Z2776,Z2776⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3885,(R u104 (R u80 Z397 80) 104),(R u104 (R u80 Z397 80) 104)⟩,⟨Z1414,(R (R Z4993 u12 12) u76 76),Z1414,Z1414⟩,⟨Z2241,Z5689,Z2241,Z2241⟩,⟨Z2950,(R (R Z7115 u24 24) u88 88),Z2950,Z2950⟩⟩,⟨⟨(R u80 Z755 80),Z4194,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1581 93),(R Z5064 u78 78),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2396 45),Z6012,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7735,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),(R Z4782 u126 126),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,(R (R Z5290 u103 103) u126 126),Z1853,Z1853⟩,⟨Z2646,(R (R Z6452 u24 24) u88 88),Z2646,Z2646⟩⟩,⟨⟨Z276,Z3764,Z276,Z276⟩,⟨Z1328,(R (R Z4942 u12 12) u76 76),Z1328,Z1328⟩,⟨(R u109 Z2128 109),(R (R Z5483 u103 103) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2803,Z6797,Z2803,Z2803⟩⟩,⟨⟨Z478,(R Z4040 u124 124),Z478,Z478⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R Z5011 u12 12) u76 76),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z5786 u124 124) u126 126),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨(R Z2997 u126 126),(R (R Z7337 u24 24) u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4314,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1639 128),(R (R Z5099 u78 78) u124 124),(R u128 Z1639 128),(R u128 Z1639 128)⟩,⟨(R u113 Z2507 113),Z6076,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3589,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1116 u24 24),(R Z4836 u126 126),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5327,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2676 u124 124),(R (R Z6488 u24 24) u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z309,Z3818,Z309,Z309⟩,⟨Z1356,(R (R Z4960 u12 12) u76 76),Z1356,Z1356⟩,⟨Z2183,Z5525,Z2183,Z2183⟩,⟨(R Z2838 u103 103),Z6843,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z530,(R (R Z4074 u12 12) u76 76),Z530,Z530⟩,⟨(R u93 Z1493 93),(R (R Z5028 u12 12) u76 76),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2316 109),(R Z5841 u126 126),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z7513,Z3023,Z3023⟩⟩,⟨⟨Z931,(R Z4458 u124 124),Z931,Z931⟩,⟨Z1735,(R (R Z5146 u78 78) u126 126),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6208,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z981,(R (R Z4734 u12 12) u76 76),Z981,Z981⟩,⟨Z1789,(R (R Z5191 u78 78) u124 124),Z1789,Z1789⟩,⟨Z2574,Z6284,Z2574,Z2574⟩⟩,⟨⟨Z173,Z3651,Z173,Z173⟩,⟨Z1174,(R (R (R Z4912 u12 12) u76 76) u78 78),Z1174,Z1174⟩,⟨Z1970,Z5376,Z1970,Z1970⟩,⟨Z2750,Z6576,Z2750,Z2750⟩⟩,⟨⟨(R Z352 u103 103),Z3868,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1401,(R (R Z4981 u12 12) u76 76),Z1401,Z1401⟩,⟨Z2223,Z5616,Z2223,Z2223⟩,⟨(R u49 Z2902 49),Z7025,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1552 u78 78) u126 126),(R (R (R (R Z5048 u12 12) u76 76) u112 112) u124 124),(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R u45 Z2338 45),Z5960,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3066,(R (R Z7669 u24 24) u88 88),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3462,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1009,(R (R Z4750 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1828,Z5234,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z6414,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z249,Z3732,Z249,Z249⟩,⟨(R u93 Z1286 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R u104 (R Z2078 u103 103) 104) u112 112),(R (R Z5409 u112 112) u124 124),(R (R u104 (R Z2078 u103 103) 104) u112 112),(R (R u104 (R Z2078 u103 103) 104) u112 112)⟩,⟨Z2783,Z6666,Z2783,Z2783⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z3974 u12 12) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1422,(R (R (R Z4999 u12 12) u76 76) u124 124),Z1422,Z1422⟩,⟨Z2247,(R (R Z5699 u112 112) u124 124),Z2247,Z2247⟩,⟨Z2959,(R (R Z7176 u24 24) u88 88),Z2959,Z2959⟩⟩,⟨⟨Z776,Z4265,Z776,Z776⟩,⟨(R u93 Z1591 93),(R (R Z5070 u78 78) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6030,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3180 u64 64),Z7749,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3533,Z87,Z87⟩,⟨(R Z1041 u88 88),Z4792,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1857 104),Z5302,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2650,(R (R Z6460 u24 24) u88 88),Z2650,Z2650⟩⟩,⟨⟨Z286,Z3771,Z286,Z286⟩,⟨Z1341,(R (R (R Z4947 u12 12) u76 76) u112 112),Z1341,Z1341⟩,⟨Z2151,Z5493,Z2151,Z2151⟩,⟨Z2807,(R (R Z6806 u24 24) u88 88),Z2807,Z2807⟩⟩,⟨⟨Z505,(R (R (R Z4052 u12 12) u76 76) u78 78),Z505,Z505⟩,⟨(R u29 Z1475 29),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2297 45),(R (R Z5808 u112 112) u124 124),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3002,(R (R Z7341 u24 24) u88 88),Z3002,Z3002⟩⟩,⟨⟨Z906,Z4336,Z906,Z906⟩,⟨Z1659,(R Z5108 u78 78),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R (R Z6122 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R u128 (R (R (R Z3313 u112 112) u124 124) u126 126) 128)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3613,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R (R Z4881 u103 103) u126 126),Z1139,Z1139⟩,⟨Z1930,(R Z5337 u124 124),Z1930,Z1930⟩,⟨(R Z2680 u124 124),Z6512,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z318,Z3827,Z318,Z318⟩,⟨Z1360,(R (R (R Z4964 u12 12) u76 76) u126 126),Z1360,Z1360⟩,⟨Z2187,Z5545,Z2187,Z2187⟩,⟨(R (R Z2861 u40 40) u64 64),Z6851,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z550,(R (R Z4082 u12 12) u76 76),Z550,Z550⟩,⟨(R u93 Z1497 93),(R (R (R Z5032 u12 12) u76 76) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2320 109),(R (R Z5850 u124 124) u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3042,Z7536,Z3042,Z3042⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨Z1750,(R Z5164 u78 78),Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z6238,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z986,(R (R Z4738 u12 12) u76 76),Z986,Z986⟩,⟨Z1811,(R Z5200 u103 103),Z1811,Z1811⟩,⟨(R u49 Z2578 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z186,Z3684,Z186,Z186⟩,⟨Z1193,(R (R (R (R Z4916 u12 12) u76 76) u78 78) u112 112),Z1193,Z1193⟩,⟨Z1993,Z5381,Z1993,Z1993⟩,⟨Z2755,Z6594,Z2755,Z2755⟩⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),Z3876,(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1406,(R (R Z4985 u12 12) u76 76),Z1406,Z1406⟩,⟨Z2231,(R (R Z5644 u112 112) u124 124),Z2231,Z2231⟩,⟨(R u113 Z2921 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4115 u12 12) u76 76) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1557 29),(R (R (R Z5052 u12 12) u76 76) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2382,Z5980,Z2382,Z2382⟩,⟨(R Z3073 u64 64),(R (R Z7680 u24 24) u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3488,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z4761 u78 78),Z1023,Z1023⟩,⟨Z1838,Z5246,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z258,Z3738,Z258,Z258⟩,⟨(R u93 Z1299 93),(R (R (R Z4932 u12 12) u76 76) u112 112),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2095 45),(R Z5416 u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2790,Z6692,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z441 65),Z4000,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1431,(R (R Z5003 u12 12) u76 76),Z1431,Z1431⟩,⟨Z2254,Z5768,Z2254,Z2254⟩,⟨Z2967,Z7275,Z2967,Z2967⟩⟩,⟨⟨(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),Z4276,(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z826 u76 76) u78 78) 80) u112 112)⟩,⟨(R u93 Z1595 93),(R Z5078 u78 78),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6046,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3211,Z7777,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R Z4808 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1862 104),(R Z5311 u124 124),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2654,(R (R Z6472 u24 24) u88 88),Z2654,Z2654⟩⟩,⟨⟨(R Z295 u78 78),Z3794,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1347,(R (R Z4952 u12 12) u76 76),Z1347,Z1347⟩,⟨Z2159,(R Z5502 u112 112),Z2159,Z2159⟩,⟨Z2818,(R (R Z6823 u24 24) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4064 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1485 93),(R (R Z5020 u12 12) u76 76),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2303 45),(R (R Z5818 u103 103) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3007,(R (R Z7502 u24 24) u88 88),Z3007,Z3007⟩⟩,⟨⟨Z922,(R Z4360 u124 124),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5114 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3618,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1144 u88 88),(R Z4898 u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z1951 104),Z5342,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u113 Z2719 113),Z6524,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,Z3840,Z328,Z328⟩,⟨Z1370,(R (R Z4968 u12 12) u76 76),Z1370,Z1370⟩,⟨Z2198,(R (R Z5578 u112 112) u124 124),Z2198,Z2198⟩,⟨(R u128 Z2868 128),Z6866,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨Z556,(R (R (R Z4091 u12 12) u76 76) u103 103),Z556,Z556⟩,⟨(R u29 Z1502 29),(R (R Z5036 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2324 109),(R (R Z5863 u112 112) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3046 u124 124),(R (R Z7575 u24 24) u88 88),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z958,(R Z4624 u103 103),Z958,Z958⟩,⟨Z1756,(R (R Z5171 u78 78) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2531 49),(R (R Z6246 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3372,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z968,(R Z4666 u126 126),Z968,Z968⟩,⟨Z1765,(R (R (R Z5184 u78 78) u112 112) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z6260,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z148,Z3637,Z148,Z148⟩,⟨Z1161,(R (R (R Z4905 u12 12) u76 76) u78 78),Z1161,Z1161⟩,⟨(R u104 Z1961 104),Z5351,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2737,Z6548,Z2737,Z2737⟩⟩,⟨⟨Z340,Z3850,Z340,Z340⟩,⟨Z1381,(R (R Z4973 u12 12) u76 76),Z1381,Z1381⟩,⟨Z2206,Z5588,Z2206,Z2206⟩,⟨(R u128 Z2877 128),(R (R Z6972 u24 24) u88 88),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4097 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1507 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2331 45),(R (R Z5868 u112 112) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3051,(R (R Z7638 u24 24) u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3451,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z993,(R (R (R Z4743 u12 12) u76 76) u103 103),Z993,Z993⟩,⟨(R Z1817 u103 103),Z5221,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),Z6376,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z193 u76 76),Z3710,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1199 u88 88),(R (R Z4921 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2001 u40 40),(R (R Z5394 u103 103) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2770,Z6640,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z390 80),Z3881,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1411,(R (R Z4990 u12 12) u76 76),Z1411,Z1411⟩,⟨Z2238,(R Z5664 u103 103),Z2238,Z2238⟩,⟨Z2942,(R (R Z7111 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R Z747 u16 16),(R Z4152 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1568 29),(R Z5058 u78 78),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2393 45),Z5996,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7716,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1031,Z4771,Z1031,Z1031⟩,⟨(R u104 Z1850 104),(R Z5286 u103 103),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2642,Z6442,Z2642,Z2642⟩⟩,⟨⟨Z265,Z3761,Z265,Z265⟩,⟨Z1322,(R (R Z4937 u12 12) u76 76),Z1322,Z1322⟩,⟨(R u109 Z2116 109),(R Z5438 u112 112),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2797,(R (R Z6736 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨Z465,Z4024,Z465,Z465⟩,⟨Z1450,(R (R Z5008 u12 12) u76 76),Z1450,Z1450⟩,⟨(R Z2266 u12 12),Z5778,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7333 u24 24) u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4302 u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z5086 u78 78) u126 126),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6062,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3579,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1095,(R Z4823 u124 124),Z1095,Z1095⟩,⟨(R u45 Z1873 45),(R Z5324 u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2670,(R (R Z6482 u24 24) u88 88),Z2670,Z2670⟩⟩,⟨⟨Z303,Z3810,Z303,Z303⟩,⟨Z1353,(R (R Z4957 u12 12) u76 76),Z1353,Z1353⟩,⟨Z2177,(R Z5518 u124 124),Z2177,Z2177⟩,⟨(R Z2834 u103 103),Z6839,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z525,(R (R Z4070 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1490 93),(R (R Z5025 u12 12) u76 76),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2313 109),(R (R (R Z5835 u103 103) u124 124) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,(R (R Z7508 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z927,(R Z4412 u124 124),Z927,Z927⟩,⟨Z1712,(R Z5134 u78 78),Z1712,Z1712⟩,⟨(R u113 Z2520 113),Z6194,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z972,(R Z4712 u124 124),Z972,Z972⟩,⟨Z1784,(R (R Z5188 u78 78) u126 126),Z1784,Z1784⟩,⟨(R u113 Z2556 113),Z6276,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3644,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),(R (R (R Z4909 u12 12) u76 76) u78 78),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u104 Z1966 104),(R Z5361 u126 126),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2745,Z6560,Z2745,Z2745⟩⟩,⟨⟨(R Z349 u103 103),Z3860,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1395,(R (R (R Z4977 u12 12) u76 76) u126 126),Z1395,Z1395⟩,⟨Z2219,Z5610,Z2219,Z2219⟩,⟨Z2893,Z6990,Z2893,Z2893⟩⟩,⟨⟨Z618,(R (R (R Z4104 u12 12) u76 76) u112 112),Z618,Z618⟩,⟨(R u93 Z1527 93),(R (R (R Z5045 u12 12) u76 76) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2335 45),Z5910,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3060,(R (R Z7657 u24 24) u88 88),Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3456,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z4747 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1822,(R Z5230 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3725,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1273 29),(R (R Z4925 u12 12) u76 76),(R u29 Z1273 29),(R u29 Z1273 29)⟩,⟨(R u104 Z2072 104),(R Z5403 u112 112),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2779,Z6656,Z2779,Z2779⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1415,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1415,Z1415⟩,⟨Z2242,(R Z5691 u126 126),Z2242,Z2242⟩,⟨Z2952,(R (R Z7116 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u80 Z757 80),(R Z4224 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1582 93),(R (R Z5065 u78 78) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2397 45),Z6016,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7736,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),Z4785,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,(R Z5291 u103 103),Z1854,Z1854⟩,⟨Z2647,(R (R Z6454 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z277,Z3765,Z277,Z277⟩,⟨Z1329,(R (R Z4943 u12 12) u76 76),Z1329,Z1329⟩,⟨Z2136,(R (R Z5486 u103 103) u126 126),Z2136,Z2136⟩,⟨Z2804,Z6799,Z2804,Z2804⟩⟩,⟨⟨(R Z481 u12 12),Z4048,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1468 29),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),(R Z5787 u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R (R Z2998 u124 124) u126 126),(R (R Z7338 u24 24) u88 88),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4316,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5100 u78 78) u126 126),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u113 Z2508 113),Z6078,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3591,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1117 u24 24),(R Z4847 u126 126),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5330,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2677,Z6496,Z2677,Z2677⟩⟩,⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1357,(R (R (R Z4961 u12 12) u76 76) u112 112),Z1357,Z1357⟩,⟨Z2184,Z5526,Z2184,Z2184⟩,⟨(R Z2839 u103 103),Z6845,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z531,(R (R Z4077 u12 12) u76 76),Z531,Z531⟩,⟨(R u93 Z1494 93),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2317 109),Z5842,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3037,Z7515,Z3037,Z3037⟩⟩,⟨⟨Z932,(R Z4462 u126 126),Z932,Z932⟩,⟨Z1736,(R (R Z5160 u78 78) u112 112),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6212,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z983,(R (R Z4735 u12 12) u76 76),Z983,Z983⟩,⟨Z1791,(R (R Z5192 u78 78) u126 126),Z1791,Z1791⟩,⟨Z2575,Z6288,Z2575,Z2575⟩⟩,⟨⟨Z177,Z3675,Z177,Z177⟩,⟨Z1186,(R (R (R (R Z4913 u12 12) u76 76) u78 78) u103 103),Z1186,Z1186⟩,⟨Z1975,(R Z5377 u112 112),Z1975,Z1975⟩,⟨Z2751,Z6578,Z2751,Z2751⟩⟩,⟨⟨Z353,Z3873,Z353,Z353⟩,⟨Z1402,(R (R Z4982 u12 12) u76 76),Z1402,Z1402⟩,⟨Z2224,(R (R Z5629 u103 103) u124 124),Z2224,Z2224⟩,⟨(R u49 Z2907 49),Z7034,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1554 29),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2339 45),Z5964,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3067,(R (R Z7671 u24 24) u88 88),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3463,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1017,(R Z4752 u78 78),Z1017,Z1017⟩,⟨Z1832,Z5240,Z1832,Z1832⟩,⟨(R u113 Z2613 113),Z6416,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z251,Z3733,Z251,Z251⟩,⟨(R u93 Z1287 93),(R (R (R Z4929 u12 12) u76 76) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R Z5410 u112 112) u126 126),(R (R u104 (R Z2080 u103 103) 104) u112 112),(R (R u104 (R Z2080 u103 103) 104) u112 112)⟩,⟨(R Z2784 u126 126),Z6668,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z3986,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1424,(R (R (R Z5000 u12 12) u76 76) u126 126),Z1424,Z1424⟩,⟨Z2248,(R Z5707 u126 126),Z2248,Z2248⟩,⟨Z2961,(R (R Z7203 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u80 Z811 80),Z4266,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1592 93),(R (R Z5071 u78 78) u126 126),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),Z6034,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3181 u64 64),Z7751,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3536,Z88,Z88⟩,⟨Z1042,(R Z4796 u124 124),Z1042,Z1042⟩,⟨Z1858,(R Z5303 u112 112),Z1858,Z1858⟩,⟨Z2651,(R (R Z6466 u24 24) u88 88),Z2651,Z2651⟩⟩,⟨⟨Z289,Z3773,Z289,Z289⟩,⟨Z1342,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1342,Z1342⟩,⟨Z2152,(R Z5499 u112 112),Z2152,Z2152⟩,⟨Z2810,Z6811,Z2810,Z2810⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4058 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1477 29),(R (R Z5017 u12 12) u76 76),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),(R (R Z5809 u112 112) u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3004,(R (R Z7489 u24 24) u88 88),Z3004,Z3004⟩⟩,⟨⟨Z907,(R Z4338 u103 103),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5110 u78 78) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2512 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3614,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1140,(R Z4882 u103 103),Z1140,Z1140⟩,⟨Z1943,(R Z5338 u126 126),Z1943,Z1943⟩,⟨(R u49 Z2682 49),Z6516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z320,Z3829,Z320,Z320⟩,⟨Z1364,(R (R Z4965 u12 12) u76 76),Z1364,Z1364⟩,⟨Z2188,(R Z5557 u126 126),Z2188,Z2188⟩,⟨(R (R (R Z2864 u24 24) u40 40) u64 64),Z6853,(R (R (R Z2864 u24 24) u40 40) u64 64),(R (R (R Z2864 u24 24) u40 40) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4084 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5033 u12 12) u76 76) u103 103) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2321 109),(R Z5851 u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3043,(R (R Z7567 u24 24) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z941,(R Z4577 u124 124),Z941,Z941⟩,⟨Z1751,(R (R Z5165 u78 78) u103 103),Z1751,Z1751⟩,⟨(R u49 Z2528 49),Z6240,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z988,(R (R Z4739 u12 12) u76 76),Z988,Z988⟩,⟨(R Z1812 u103 103),Z5204,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),Z6360,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z188 u76 76),Z3697,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1195 u88 88),(R (R (R Z4917 u12 12) u76 76) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,(R Z5385 u112 112),Z1995,Z1995⟩,⟨Z2757,Z6596,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z381 80),Z3877,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1407,(R (R (R Z4986 u12 12) u76 76) u112 112),Z1407,Z1407⟩,⟨Z2233,(R (R Z5645 u112 112) u126 126),Z2233,Z2233⟩,⟨(R u113 Z2928 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4116 u12 12) u76 76) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R Z5053 u12 12) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2383 45),(R (R Z5982 u24 24) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3075 u64 64),Z7692,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3489,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1024,(R (R Z4763 u78 78) u112 112),Z1024,Z1024⟩,⟨(R u104 Z1845 104),(R Z5250 u103 103),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z261,Z3756,Z261,Z261⟩,⟨Z1304,(R (R Z4933 u12 12) u76 76),Z1304,Z1304⟩,⟨(R u45 Z2096 45),Z5424,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2793,Z6694,Z2793,Z2793⟩⟩,⟨⟨(R u65 Z446 65),Z4010,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1437 u12 12),(R (R (R Z5004 u12 12) u76 76) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨Z2256,(R Z5771 u124 124),Z2256,Z2256⟩,⟨Z2970,Z7280,Z2970,Z2970⟩⟩,⟨⟨(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),Z4278,(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112),(R (R u80 (R (R Z829 u76 76) u78 78) 80) u112 112)⟩,⟨Z1606,(R (R Z5080 u78 78) u103 103),Z1606,Z1606⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6050,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3232 u64 64),Z7779,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R Z4810 u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1863 104),(R Z5312 u126 126),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2660,(R (R Z6474 u24 24) u88 88),Z2660,Z2660⟩⟩,⟨⟨(R Z297 u78 78),Z3795,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1348,(R (R Z4953 u12 12) u76 76),Z1348,Z1348⟩,⟨Z2164,(R (R Z5506 u124 124) u126 126),Z2164,Z2164⟩,⟨Z2820,(R (R Z6826 u24 24) u88 88),Z2820,Z2820⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4065 u12 12) u76 76),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u93 Z1486 93),(R (R (R Z5021 u12 12) u76 76) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2304 45),(R (R Z5820 u103 103) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3008,(R (R Z7503 u24 24) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z923,(R Z4362 u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5119 u78 78) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2516 113),Z6184,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3619,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z4899 u126 126),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 Z1953 104),Z5343,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u113 Z2720 113),Z6526,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,Z3842,Z329,Z329⟩,⟨Z1374,(R (R Z4969 u12 12) u76 76),Z1374,Z1374⟩,⟨Z2199,(R (R Z5579 u112 112) u126 126),Z2199,Z2199⟩,⟨(R u104 Z2869 104),Z6875,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z557,(R (R (R Z4092 u12 12) u76 76) u103 103),Z557,Z557⟩,⟨(R u29 Z1503 29),(R (R (R Z5037 u12 12) u76 76) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2325 109),(R (R Z5864 u112 112) u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3047 u124 124),Z7581,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z959,(R Z4636 u103 103),Z959,Z959⟩,⟨Z1759,(R (R Z5176 u78 78) u126 126),Z1759,Z1759⟩,⟨(R u49 Z2532 49),(R (R Z6248 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3352⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30485 ok30485)
